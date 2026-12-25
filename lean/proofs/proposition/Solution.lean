import Target
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic


private abbrev KS := KimStantonField
private abbrev KSPS := PowerSeries KS
private abbrev MVPS := MvPowerSeries (Fin 3) ℤ

private noncomputable def toFS (m : KimStantonMonomial) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm m

private lemma toFS_zero : toFS (0 : KimStantonMonomial) = 0 := by
  ext i; simp [toFS]

private lemma toFS_add (m₁ m₂ : KimStantonMonomial) : toFS (m₁ + m₂) = toFS m₁ + toFS m₂ := by
  ext i; simp [toFS]

private lemma toFS_apply (m : KimStantonMonomial) (i : Fin 3) : toFS m i = m i := rfl

private lemma toFS_inj {m₁ m₂ : KimStantonMonomial} (h : toFS m₁ = toFS m₂) : m₁ = m₂ := by
  funext i
  exact congrArg (fun f => f i) h

private def HasFinFibers (X : KimStantonSignedClass) : Prop :=
  ∀ m : KimStantonMonomial, Finite {o : X.Object // X.exponents o = m}

private def signInt (b : Bool) : ℤ :=
  if b then -1 else 1

private lemma signInt_not (b : Bool) : signInt (!b) = -signInt b := by
  cases b <;> rfl

private lemma signInt_xor (a b : Bool) : signInt (xor a b) = signInt a * signInt b := by
  cases a <;> cases b <;> rfl

private noncomputable def signedCount (X : KimStantonSignedClass) (m : KimStantonMonomial) : ℤ :=
  ∑' o : {o : X.Object // X.exponents o = m}, signInt (X.negative o.1)

private noncomputable def gf (X : KimStantonSignedClass) : MVPS :=
  fun s => signedCount X (fun i => s i)

private lemma gf_coeff (X : KimStantonSignedClass) (s : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff s (gf X) = signedCount X (fun i => s i) := rfl

private lemma hasFinFibers_add {X Y : KimStantonSignedClass}
    (hX : HasFinFibers X) (hY : HasFinFibers Y) :
    HasFinFibers (kimStantonAdd X Y) := by
  intro m
  have : Finite {o : X.Object // X.exponents o = m} := hX m
  have : Finite {o : Y.Object // Y.exponents o = m} := hY m
  let e : {o : X.Object ⊕ Y.Object // Sum.elim X.exponents Y.exponents o = m} ≃
      {o : X.Object // X.exponents o = m} ⊕ {o : Y.Object // Y.exponents o = m} :=
    { toFun := fun ⟨o, ho⟩ => match o, ho with
        | Sum.inl x, hx => Sum.inl ⟨x, hx⟩
        | Sum.inr y, hy => Sum.inr ⟨y, hy⟩
      invFun := fun s => match s with
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩
        | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
      left_inv := fun ⟨o, ho⟩ => by cases o <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  exact Finite.of_equiv _ e.symm

private lemma hasFinFibers_neg {X : KimStantonSignedClass} (hX : HasFinFibers X) :
    HasFinFibers (kimStantonNegate X) := hX

private lemma hasFinFibers_singleton (w : KimStantonMonomial) :
    HasFinFibers (kimStantonSingleton w) := by
  intro m
  dsimp only [kimStantonSingleton]
  infer_instance

private lemma hasFinFibers_marker (w : KimStantonMonomial) :
    HasFinFibers (kimStantonMarker w) := by
  intro m
  dsimp only [kimStantonMarker]
  infer_instance

private lemma hasFinFibers_part {w : KimStantonMonomial} (hw : w ≠ 0) :
    HasFinFibers (kimStantonPart w) := by
  intro m
  have hne : ∃ i : Fin 3, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  rcases hne with ⟨i, hi⟩
  have hpos : 0 < w i := Nat.pos_of_ne_zero hi
  let f : {c : ℕ // (fun j => c * w j) = m} → Fin (m i + 1) :=
    fun ⟨c, hc⟩ => ⟨c, Nat.lt_succ_of_le (by
      have h1 : c * w i = m i := congrArg (fun g => g i) hc
      calc c = c * 1 := (Nat.mul_one c).symm
        _ ≤ c * w i := Nat.mul_le_mul_left c hpos
        _ = m i := h1)⟩
  have hf : Function.Injective f := by
    intro ⟨c₁, _⟩ ⟨c₂, _⟩ h
    ext
    exact congrArg Fin.val h
  exact Finite.of_injective f hf

private lemma hasFinFibers_mul {X Y : KimStantonSignedClass}
    (hX : HasFinFibers X) (hY : HasFinFibers Y) :
    HasFinFibers (kimStantonMultiply X Y) := by
  intro m
  let s := toFS m
  have : ∀ p : Finset.antidiagonal s, Finite {o : X.Object // X.exponents o = fun i => p.1.1 i} :=
    fun p => hX _
  have : ∀ p : Finset.antidiagonal s, Finite {o : Y.Object // Y.exponents o = fun i => p.1.2 i} :=
    fun p => hY _
  let e : {p : X.Object × Y.Object // X.exponents p.1 + Y.exponents p.2 = m} ≃
      (p : Finset.antidiagonal s) ×
        ({o : X.Object // X.exponents o = fun i => p.1.1 i} ×
         {o : Y.Object // Y.exponents o = fun i => p.1.2 i}) :=
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ =>
        ⟨⟨(toFS (X.exponents x), toFS (Y.exponents y)), by
          rw [Finset.mem_antidiagonal, ← toFS_add, hxy]⟩,
         ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩⟩
      invFun := fun ⟨⟨⟨s₁, s₂⟩, hs⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩ =>
        ⟨(x, y), by
          rw [Finset.mem_antidiagonal] at hs
          funext i
          have h1 := congrArg (fun f => f i) hs
          simp only [Finsupp.coe_add, Pi.add_apply, s, toFS_apply] at h1
          simp only [Pi.add_apply, hx, hy]
          exact h1⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨s₁, s₂⟩, hs⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩ => by
        have h1 : toFS (X.exponents x) = s₁ := by ext i; simp [toFS, hx]
        have h2 : toFS (Y.exponents y) = s₂ := by ext i; simp [toFS, hy]
        cases h1; cases h2; rfl }
  exact Finite.of_equiv _ e.symm

private lemma gf_add {X Y : KimStantonSignedClass}
    (hX : HasFinFibers X) (hY : HasFinFibers Y) :
    gf (kimStantonAdd X Y) = gf X + gf Y := by
  ext s
  simp only [gf_coeff, map_add, signedCount, kimStantonAdd]
  set m : KimStantonMonomial := fun i => s i
  have : Finite {o : X.Object // X.exponents o = m} := hX m
  have : Finite {o : Y.Object // Y.exponents o = m} := hY m
  let e : {o : X.Object ⊕ Y.Object // Sum.elim X.exponents Y.exponents o = m} ≃
      {o : X.Object // X.exponents o = m} ⊕ {o : Y.Object // Y.exponents o = m} :=
    { toFun := fun ⟨o, ho⟩ => match o, ho with
        | Sum.inl x, hx => Sum.inl ⟨x, hx⟩
        | Sum.inr y, hy => Sum.inr ⟨y, hy⟩
      invFun := fun s => match s with
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, hx⟩
        | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, hy⟩
      left_inv := fun ⟨o, ho⟩ => by cases o <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  have h1 : (∑' o : {o : X.Object ⊕ Y.Object // Sum.elim X.exponents Y.exponents o = m},
      signInt (Sum.elim X.negative Y.negative o.1)) =
      ∑' u : {o : X.Object // X.exponents o = m} ⊕ {o : Y.Object // Y.exponents o = m},
        Sum.elim (fun x => signInt (X.negative x.1)) (fun y => signInt (Y.negative y.1)) u := by
    rw [← e.tsum_eq]
    congr 1; ext ⟨o, ho⟩; cases o <;> rfl
  rw [h1]
  let _ := Fintype.ofFinite {o : X.Object // X.exponents o = m}
  let _ := Fintype.ofFinite {o : Y.Object // Y.exponents o = m}
  simp [tsum_fintype, Fintype.sum_sum_type]

private lemma gf_neg (X : KimStantonSignedClass) :
    gf (kimStantonNegate X) = -gf X := by
  ext s
  simp only [gf_coeff, map_neg, signedCount, kimStantonNegate, signInt_not, tsum_neg]

private lemma gf_mul {X Y : KimStantonSignedClass}
    (hX : HasFinFibers X) (hY : HasFinFibers Y) :
    gf (kimStantonMultiply X Y) = gf X * gf Y := by
  ext s
  rw [gf_coeff, MvPowerSeries.coeff_mul]
  set m : KimStantonMonomial := fun i => s i
  have hs : toFS m = s := by ext i; rfl
  have : ∀ p : Finset.antidiagonal s, Finite {o : X.Object // X.exponents o = fun i => p.1.1 i} :=
    fun p => hX _
  have : ∀ p : Finset.antidiagonal s, Finite {o : Y.Object // Y.exponents o = fun i => p.1.2 i} :=
    fun p => hY _
  let e : {p : X.Object × Y.Object // X.exponents p.1 + Y.exponents p.2 = m} ≃
      (p : Finset.antidiagonal s) ×
        ({o : X.Object // X.exponents o = fun i => p.1.1 i} ×
         {o : Y.Object // Y.exponents o = fun i => p.1.2 i}) :=
    { toFun := fun ⟨⟨x, y⟩, hxy⟩ =>
        ⟨⟨(toFS (X.exponents x), toFS (Y.exponents y)), by
          rw [Finset.mem_antidiagonal, ← toFS_add, hxy, hs]⟩,
         ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩⟩
      invFun := fun ⟨⟨⟨s₁, s₂⟩, h12⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩ =>
        ⟨(x, y), by
          rw [Finset.mem_antidiagonal] at h12
          funext i
          have h1 := congrArg (fun f => f i) h12
          simp only [Finsupp.coe_add, Pi.add_apply] at h1
          simp only [Pi.add_apply, hx, hy, m]
          exact h1⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨s₁, s₂⟩, h12⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩ => by
        have h1 : toFS (X.exponents x) = s₁ := by ext i; simp [toFS, hx]
        have h2 : toFS (Y.exponents y) = s₂ := by ext i; simp [toFS, hy]
        cases h1; cases h2; rfl }
  have h1 : signedCount (kimStantonMultiply X Y) m =
      ∑' u : (p : Finset.antidiagonal s) ×
        ({o : X.Object // X.exponents o = fun i => p.1.1 i} ×
         {o : Y.Object // Y.exponents o = fun i => p.1.2 i}),
        signInt (X.negative u.2.1.1) * signInt (Y.negative u.2.2.1) := by
    unfold signedCount
    rw [← e.tsum_eq]
    congr 1; ext ⟨⟨x, y⟩, hxy⟩
    exact signInt_xor _ _
  rw [h1]
  let _ : ∀ p : Finset.antidiagonal s, Fintype {o : X.Object // X.exponents o = fun i => p.1.1 i} :=
    fun p => Fintype.ofFinite _
  let _ : ∀ p : Finset.antidiagonal s, Fintype {o : Y.Object // Y.exponents o = fun i => p.1.2 i} :=
    fun p => Fintype.ofFinite _
  rw [tsum_fintype, Fintype.sum_sigma]
  rw [← Finset.sum_attach (Finset.antidiagonal s)]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  simp only [gf_coeff, signedCount, tsum_fintype]

private noncomputable def factor (w : KimStantonMonomial) : MVPS :=
  1 - MvPowerSeries.monomial (toFS w) 1

private lemma gf_singleton (w : KimStantonMonomial) :
    gf (kimStantonSingleton w) = MvPowerSeries.monomial (toFS w) 1 := by
  ext s
  rw [gf_coeff, MvPowerSeries.coeff_monomial]
  unfold signedCount
  dsimp only [kimStantonSingleton]
  by_cases h : toFS w = s
  · subst h
    let _ : Unique {o : Unit // w = fun i => (toFS w) i} :=
      ⟨⟨⟨(), rfl⟩⟩, fun ⟨⟨⟩, _⟩ => rfl⟩
    rw [tsum_fintype, Fintype.sum_unique, ite_eq_left_iff.mpr (fun hne => absurd rfl hne)]
    rfl
  · have : IsEmpty {o : Unit // w = fun i => s i} :=
      ⟨fun ⟨_, hw⟩ => h (by ext i; exact congrArg (fun f => f i) hw)⟩
    rw [tsum_empty, ite_eq_right_iff.mpr (fun hs => absurd hs.symm h)]

private lemma gf_marker {w : KimStantonMonomial} :
    gf (kimStantonMarker w) = factor w := by
  ext s
  rw [gf_coeff, factor, map_sub, MvPowerSeries.coeff_one, MvPowerSeries.coeff_monomial]
  unfold signedCount
  dsimp only [kimStantonMarker, id]
  rw [tsum_fintype]
  have hsum : (∑ o : {b : Bool // (if b then w else 0) = fun i => s i}, signInt o.1) =
      (if (0 : KimStantonMonomial) = fun i => s i then (1 : ℤ) else 0) +
      (if w = fun i => s i then (-1 : ℤ) else 0) := by
    have h1 : (∑ o : {b : Bool // (if b then w else 0) = fun i => s i}, signInt o.1) =
        ∑ b ∈ Finset.univ.filter (fun b : Bool => (if b then w else 0) = fun i => s i), signInt b := by
      exact (Finset.sum_subtype _ (fun _ => by simp) (fun b => signInt b)).symm
    rw [h1, Finset.sum_filter]
    simp [signInt]
    ring
  rw [hsum]
  have h0eq : ((0 : KimStantonMonomial) = fun i => s i) ↔ s = 0 := by
    constructor
    · intro h; ext i; exact (congrArg (fun f => f i) h).symm
    · intro h; subst h; rfl
  have hweq : (w = fun i => s i) ↔ s = toFS w := by
    constructor
    · intro h; ext i; exact (congrArg (fun f => f i) h).symm
    · intro h; subst h; rfl
  rw [if_congr h0eq rfl rfl, if_congr hweq rfl rfl]
  split_ifs <;> ring

private lemma factor_mul_gf_part {w : KimStantonMonomial} (hw : w ≠ 0) :
    factor w * gf (kimStantonPart w) = 1 := by
  classical
  have hval : ∀ s : Fin 3 →₀ ℕ,
      MvPowerSeries.coeff s (gf (kimStantonPart w)) =
        if ∃ c : ℕ, c • toFS w = s then 1 else 0 := by
    intro s
    rw [gf_coeff]
    unfold signedCount
    dsimp only [kimStantonPart]
    have hsub : Subsingleton {c : ℕ // (fun i => c * w i) = fun i => s i} := by
      constructor
      intro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
      ext
      have hne : ∃ i : Fin 3, w i ≠ 0 := by
        by_contra h; push Not at h; exact hw (funext h)
      rcases hne with ⟨i, hi⟩
      have h1i : c₁ * w i = s i := congrArg (fun f => f i) h₁
      have h2i : c₂ * w i = s i := congrArg (fun f => f i) h₂
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) (h1i.trans h2i.symm)
    by_cases h : ∃ c : ℕ, c • toFS w = s
    · rcases h with ⟨c, hc⟩
      have hc' : (fun i => c * w i) = fun i => s i := by
        funext i
        have := congrArg (fun f => f i) hc
        simpa [toFS] using this
      let _ : Unique {c : ℕ // (fun i => c * w i) = fun i => s i} :=
        ⟨⟨⟨c, hc'⟩⟩, fun x => Subsingleton.elim x _⟩
      rw [tsum_fintype, Fintype.sum_unique,
        ite_eq_left_iff.mpr (fun hne => absurd ⟨c, hc⟩ hne)]
      rfl
    · have : IsEmpty {c : ℕ // (fun i => c * w i) = fun i => s i} :=
        ⟨fun ⟨c, hc⟩ => h ⟨c, by ext i; simpa [toFS] using congrArg (fun f => f i) hc⟩⟩
      rw [tsum_empty, ite_eq_right_iff.mpr (fun hex => absurd hex h)]
  ext s
  rw [factor, sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul,
    MvPowerSeries.coeff_one, hval s]
  by_cases hle : toFS w ≤ s
  · rw [ite_eq_left_iff.mpr (fun h => absurd hle h), hval (s - toFS w)]
    have hs0 : s ≠ 0 := by
      intro h0; subst h0
      have h0le : (0 : Fin 3 →₀ ℕ) ≤ toFS w := fun _ => Nat.zero_le _
      have : toFS w = 0 := le_antisymm hle h0le
      exact hw (toFS_inj (this.trans toFS_zero.symm))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hs0)]
    have hiff : (∃ c : ℕ, c • toFS w = s) ↔ (∃ c : ℕ, c • toFS w = s - toFS w) := by
      constructor
      · rintro ⟨c, hc⟩
        cases c with
        | zero => simp at hc; exact absurd hc.symm hs0
        | succ c =>
          refine ⟨c, ?_⟩
          rw [succ_nsmul] at hc
          rw [← hc, add_tsub_cancel_right]
      · rintro ⟨c, hc⟩
        refine ⟨c + 1, ?_⟩
        rw [succ_nsmul, hc, tsub_add_cancel_of_le hle]
    by_cases hex : ∃ c : ℕ, c • toFS w = s
    · rw [ite_eq_left_iff.mpr (fun h => absurd hex h),
          ite_eq_left_iff.mpr (fun h => absurd (hiff.mp hex) h)]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hex),
          ite_eq_right_iff.mpr (fun h => absurd (hiff.mpr h) hex)]; ring
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hle), sub_zero]
    by_cases hs0 : s = 0
    · subst hs0
      have h0 : ∃ c : ℕ, c • toFS w = 0 := ⟨0, by simp⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
          ite_eq_left_iff.mpr (fun h => absurd h0 h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hs0)]
      have hno : ¬ ∃ c : ℕ, c • toFS w = s := by
        rintro ⟨c, hc⟩
        cases c with
        | zero => simp at hc; exact hs0 hc.symm
        | succ c =>
          apply hle
          rw [← hc, succ_nsmul]
          exact le_add_self
      rw [ite_eq_right_iff.mpr (fun h => absurd h hno)]

private lemma isUnit_factor {w : KimStantonMonomial} (hw : w ≠ 0) : IsUnit (factor w) :=
  isUnit_iff_exists_inv.mpr ⟨gf (kimStantonPart w), factor_mul_gf_part hw⟩

private lemma kimStantonQ_ne_zero (k : ℕ) (hk : 0 < k) : kimStantonQ k ≠ 0 := by
  intro h
  have := congrArg (fun f => f 2) h
  simp [kimStantonQ] at this
  omega

private lemma kimStantonC_ne_zero (k : ℕ) : kimStantonC k ≠ 0 := by
  intro h
  have := congrArg (fun f => f 1) h
  simp [kimStantonC] at this

private def splitPartitionsEquiv (n aShift cShift : ℕ) :
    (kimStantonPartitions (n + 1) aShift cShift).Object ≃
    (kimStantonMultiply (kimStantonPartitions n aShift cShift)
      (kimStantonMultiply (kimStantonPart (kimStantonQ (n + 1)))
        (kimStantonMultiply (kimStantonPart (kimStantonC (n + cShift)))
          (kimStantonMarker (kimStantonA (n + aShift)))))).Object where
  toFun := fun ⟨f₁, f₂, f₃⟩ =>
    ((fun j : Fin n => f₁ j.castSucc, fun j : Fin n => f₂ j.castSucc,
      fun j : Fin n => f₃ j.castSucc),
     (f₁ (Fin.last n), (f₂ (Fin.last n), f₃ (Fin.last n))))
  invFun := fun ⟨⟨g₁, g₂, g₃⟩, ⟨a₁, ⟨a₂, a₃⟩⟩⟩ =>
    (Fin.snoc g₁ a₁, Fin.snoc g₂ a₂, Fin.snoc g₃ a₃)
  left_inv := fun ⟨f₁, f₂, f₃⟩ => by
    dsimp only [kimStantonPartitions]
    refine Prod.ext (Fin.snoc_init_self f₁) (Prod.ext (Fin.snoc_init_self f₂) (Fin.snoc_init_self f₃))
  right_inv := fun ⟨⟨g₁, g₂, g₃⟩, ⟨a₁, ⟨a₂, a₃⟩⟩⟩ => by
    dsimp only [kimStantonMultiply, kimStantonPartitions, kimStantonPart, kimStantonMarker] at g₁ g₂ g₃ a₁ a₂ a₃ ⊢
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext j; exact Fin.snoc_castSucc (α := fun _ => ℕ) a₁ g₁ j
    · funext j; exact Fin.snoc_castSucc (α := fun _ => ℕ) a₂ g₂ j
    · funext j; exact Fin.snoc_castSucc (α := fun _ => Bool) a₃ g₃ j
    · exact Fin.snoc_last (α := fun _ => ℕ) a₁ g₁
    · exact Fin.snoc_last (α := fun _ => ℕ) a₂ g₂
    · exact Fin.snoc_last (α := fun _ => Bool) a₃ g₃

private lemma splitPartitionsEquiv_exponents (n aShift cShift : ℕ)
    (o : (kimStantonPartitions (n + 1) aShift cShift).Object) :
    (kimStantonMultiply (kimStantonPartitions n aShift cShift)
      (kimStantonMultiply (kimStantonPart (kimStantonQ (n + 1)))
        (kimStantonMultiply (kimStantonPart (kimStantonC (n + cShift)))
          (kimStantonMarker (kimStantonA (n + aShift)))))).exponents
      (splitPartitionsEquiv n aShift cShift o) =
    (kimStantonPartitions (n + 1) aShift cShift).exponents o := by
  rcases o with ⟨f₁, f₂, f₃⟩
  funext i
  simp only [kimStantonMultiply, kimStantonPartitions, kimStantonPart, kimStantonMarker,
    splitPartitionsEquiv, Pi.add_apply, Finset.sum_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Pi.smul_apply, smul_eq_mul, add_assoc]
  rfl

private lemma hasFinFibers_partitions (n aShift cShift : ℕ) :
    HasFinFibers (kimStantonPartitions n aShift cShift) := by
  induction n with
  | zero =>
    intro m
    dsimp only [kimStantonPartitions]
    infer_instance
  | succ n ih =>
    let step := kimStantonMultiply (kimStantonPartitions n aShift cShift)
      (kimStantonMultiply (kimStantonPart (kimStantonQ (n + 1)))
        (kimStantonMultiply (kimStantonPart (kimStantonC (n + cShift)))
          (kimStantonMarker (kimStantonA (n + aShift)))))
    have hstep : HasFinFibers step :=
      hasFinFibers_mul ih
        (hasFinFibers_mul (hasFinFibers_part (kimStantonQ_ne_zero (n + 1) (Nat.succ_pos n)))
          (hasFinFibers_mul (hasFinFibers_part (kimStantonC_ne_zero _))
            (hasFinFibers_marker _)))
    intro m
    have : Finite {o : step.Object // step.exponents o = m} := hstep m
    let e := splitPartitionsEquiv n aShift cShift
    let eFib : {o // (kimStantonPartitions (n + 1) aShift cShift).exponents o = m} ≃
        {o // step.exponents o = m} :=
      { toFun := fun ⟨o, ho⟩ => ⟨e o, by rw [splitPartitionsEquiv_exponents, ho]⟩
        invFun := fun ⟨o, ho⟩ => ⟨e.symm o, by
          rw [← splitPartitionsEquiv_exponents, e.apply_symm_apply, ho]⟩
        left_inv := fun ⟨o, _⟩ => by ext; exact e.symm_apply_apply o
        right_inv := fun ⟨o, _⟩ => by ext; exact e.apply_symm_apply o }
    exact Finite.of_equiv _ eFib.symm

private lemma gf_partitions_succ (n aShift cShift : ℕ) :
    gf (kimStantonPartitions (n + 1) aShift cShift) =
      gf (kimStantonPartitions n aShift cShift) *
        gf (kimStantonPart (kimStantonQ (n + 1))) *
        gf (kimStantonPart (kimStantonC (n + cShift))) *
        gf (kimStantonMarker (kimStantonA (n + aShift))) := by
  let step := kimStantonMultiply (kimStantonPartitions n aShift cShift)
    (kimStantonMultiply (kimStantonPart (kimStantonQ (n + 1)))
      (kimStantonMultiply (kimStantonPart (kimStantonC (n + cShift)))
        (kimStantonMarker (kimStantonA (n + aShift)))))
  have hgf_eq : gf (kimStantonPartitions (n + 1) aShift cShift) = gf step := by
    ext s
    simp only [gf_coeff, signedCount]
    set m : KimStantonMonomial := fun i => s i
    let e := splitPartitionsEquiv n aShift cShift
    have hneg : ∀ o, step.negative (e o) = (kimStantonPartitions (n + 1) aShift cShift).negative o := by
      intro ⟨f₁, f₂, f₃⟩
      change xor (((Finset.univ.filter (fun j : Fin n => f₃ j.castSucc = true)).card % 2) == 1)
          (xor false (xor false (f₃ (Fin.last n)))) =
        (((Finset.univ.filter (fun j : Fin (n + 1) => f₃ j = true)).card % 2) == 1)
      simp only [Bool.false_xor]
      have hcard : (Finset.univ.filter (fun j : Fin (n + 1) => f₃ j = true)).card =
          (Finset.univ.filter (fun j : Fin n => f₃ j.castSucc = true)).card +
            (if f₃ (Fin.last n) = true then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
      rw [hcard]
      set k := (Finset.univ.filter (fun j : Fin n => f₃ j.castSucc = true)).card
      cases hf : f₃ (Fin.last n)
      · simp
      · simp only [↓reduceIte, Bool.xor_true]
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · have h0' : (k + 1) % 2 = 1 := by omega
          rw [h0, h0']; rfl
        · have h1' : (k + 1) % 2 = 0 := by omega
          rw [h1, h1']; rfl
    let eFib : {o // (kimStantonPartitions (n + 1) aShift cShift).exponents o = m} ≃
        {o // step.exponents o = m} :=
      { toFun := fun ⟨o, ho⟩ => ⟨e o, by rw [splitPartitionsEquiv_exponents, ho]⟩
        invFun := fun ⟨o, ho⟩ => ⟨e.symm o, by
          rw [← splitPartitionsEquiv_exponents, e.apply_symm_apply, ho]⟩
        left_inv := fun ⟨o, _⟩ => by ext; exact e.symm_apply_apply o
        right_inv := fun ⟨o, _⟩ => by ext; exact e.apply_symm_apply o }
    rw [← eFib.tsum_eq]
    congr 1; ext ⟨o, ho⟩
    simp only [eFib, Equiv.coe_fn_mk, hneg]
  rw [hgf_eq]
  have hQ := hasFinFibers_part (kimStantonQ_ne_zero (n + 1) (Nat.succ_pos n))
  have hC := hasFinFibers_part (kimStantonC_ne_zero (n + cShift))
  have hA := hasFinFibers_marker (kimStantonA (n + aShift))
  have hP := hasFinFibers_partitions n aShift cShift
  rw [gf_mul hP (hasFinFibers_mul hQ (hasFinFibers_mul hC hA)),
      gf_mul hQ (hasFinFibers_mul hC hA),
      gf_mul hC hA]
  ring

private lemma gf_partitions_zero (aShift cShift : ℕ) :
    gf (kimStantonPartitions 0 aShift cShift) = 1 := by
  ext s
  rw [gf_coeff, MvPowerSeries.coeff_one]
  unfold signedCount
  by_cases hs : s = 0
  · subst hs
    let _ : Unique {o : (kimStantonPartitions 0 aShift cShift).Object //
        (kimStantonPartitions 0 aShift cShift).exponents o = fun i => (0 : Fin 3 →₀ ℕ) i} :=
      ⟨⟨⟨(Fin.elim0, Fin.elim0, Fin.elim0), by funext i; simp [kimStantonPartitions]⟩⟩,
       fun ⟨⟨f₁, f₂, f₃⟩, _⟩ => by
         ext
         exact Prod.ext (funext fun i => Fin.elim0 i)
           (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))⟩
    rw [tsum_fintype, Fintype.sum_unique, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    simp [kimStantonPartitions, signInt]
  · have : IsEmpty {o : (kimStantonPartitions 0 aShift cShift).Object //
        (kimStantonPartitions 0 aShift cShift).exponents o = fun i => s i} :=
      ⟨fun ⟨o, ho⟩ => hs (by
        ext i
        have := congrArg (fun f => f i) ho
        simpa [kimStantonPartitions] using this.symm)⟩
    rw [tsum_empty, ite_eq_right_iff.mpr (fun h => absurd h hs)]

private lemma factor_prod_mul_gf_partitions (n aShift cShift : ℕ) :
    (∏ j ∈ Finset.range n, factor (kimStantonQ (j + 1)) * factor (kimStantonC (j + cShift))) *
      gf (kimStantonPartitions n aShift cShift) =
    ∏ j ∈ Finset.range n, factor (kimStantonA (j + aShift)) := by
  induction n with
  | zero => simp [gf_partitions_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, gf_partitions_succ, gf_marker]
    have hQ := factor_mul_gf_part (kimStantonQ_ne_zero (n + 1) (Nat.succ_pos n))
    have hC := factor_mul_gf_part (kimStantonC_ne_zero (n + cShift))
    calc ((∏ j ∈ Finset.range n, factor (kimStantonQ (j + 1)) * factor (kimStantonC (j + cShift))) *
            (factor (kimStantonQ (n + 1)) * factor (kimStantonC (n + cShift)))) *
          (gf (kimStantonPartitions n aShift cShift) *
            gf (kimStantonPart (kimStantonQ (n + 1))) *
            gf (kimStantonPart (kimStantonC (n + cShift))) *
            factor (kimStantonA (n + aShift)))
        = ((∏ j ∈ Finset.range n, factor (kimStantonQ (j + 1)) * factor (kimStantonC (j + cShift))) *
            gf (kimStantonPartitions n aShift cShift)) *
          (factor (kimStantonQ (n + 1)) * gf (kimStantonPart (kimStantonQ (n + 1)))) *
          (factor (kimStantonC (n + cShift)) * gf (kimStantonPart (kimStantonC (n + cShift)))) *
          factor (kimStantonA (n + aShift)) := by ring
      _ = (∏ j ∈ Finset.range n, factor (kimStantonA (j + aShift))) * 1 * 1 *
          factor (kimStantonA (n + aShift)) := by rw [ih, hQ, hC]
      _ = (∏ j ∈ Finset.range n, factor (kimStantonA (j + aShift))) *
          factor (kimStantonA (n + aShift)) := by ring

private lemma pairs_of_gf_eq {X Y : KimStantonSignedClass}
    (hX : HasFinFibers X) (hY : HasFinFibers Y) (hgf : gf X = gf Y) :
    kimStantonPairs X Y := by
  classical
  set D := kimStantonAdd X (kimStantonNegate Y)
  have hD : HasFinFibers D := hasFinFibers_add hX (hasFinFibers_neg hY)
  have hzero : ∀ m : KimStantonMonomial, signedCount D m = 0 := by
    intro m
    have h1 : gf D = 0 := by
      rw [gf_add hX (hasFinFibers_neg hY), gf_neg, hgf, add_neg_cancel]
    have h2 := congrArg (MvPowerSeries.coeff (toFS m)) h1
    simpa [gf_coeff, toFS] using h2
  have hex : ∀ m : KimStantonMonomial,
      Nonempty ({o : D.Object // D.exponents o = m ∧ D.negative o = false} ≃
                {o : D.Object // D.exponents o = m ∧ D.negative o = true}) := by
    intro m
    have : Finite {o : D.Object // D.exponents o = m} := hD m
    have : Finite {o : D.Object // D.exponents o = m ∧ D.negative o = false} :=
      Finite.of_injective
        (fun x : {o : D.Object // D.exponents o = m ∧ D.negative o = false} =>
          (⟨x.1, x.2.1⟩ : {o : D.Object // D.exponents o = m}))
        (fun a b h => Subtype.ext (congrArg (fun u : {o : D.Object // D.exponents o = m} => u.1) h))
    have : Finite {o : D.Object // D.exponents o = m ∧ D.negative o = true} :=
      Finite.of_injective
        (fun x : {o : D.Object // D.exponents o = m ∧ D.negative o = true} =>
          (⟨x.1, x.2.1⟩ : {o : D.Object // D.exponents o = m}))
        (fun a b h => Subtype.ext (congrArg (fun u : {o : D.Object // D.exponents o = m} => u.1) h))
    let _ : Fintype {o : D.Object // D.exponents o = m} := Fintype.ofFinite _
    let _ : Fintype {o : D.Object // D.exponents o = m ∧ D.negative o = false} :=
      Fintype.ofFinite _
    let _ : Fintype {o : D.Object // D.exponents o = m ∧ D.negative o = true} :=
      Fintype.ofFinite _
    have hsplit : signedCount D m =
        (Fintype.card {o : D.Object // D.exponents o = m ∧ D.negative o = false} : ℤ) -
        (Fintype.card {o : D.Object // D.exponents o = m ∧ D.negative o = true} : ℤ) := by
      unfold signedCount
      rw [tsum_fintype]
      let P : Finset {o : D.Object // D.exponents o = m} :=
        Finset.univ.filter (fun o => D.negative o.1 = false)
      let N : Finset {o : D.Object // D.exponents o = m} :=
        Finset.univ.filter (fun o => D.negative o.1 = true)
      have hdisj : Disjoint P N := by
        rw [Finset.disjoint_filter]
        intro x _ h1 h2; rw [h1] at h2; exact Bool.false_ne_true h2
      have hunion : P ∪ N = Finset.univ := by
        ext x; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        cases D.negative x.1 <;> simp
      rw [← hunion, Finset.sum_union hdisj]
      have hP : ∑ x ∈ P, signInt (D.negative x.1) = (P.card : ℤ) := by
        calc ∑ x ∈ P, signInt (D.negative x.1) = ∑ _x ∈ P, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              simp only [P, Finset.mem_filter] at hx
              simp [signInt, hx.2]
          _ = (P.card : ℤ) := by simp
      have hN : ∑ x ∈ N, signInt (D.negative x.1) = -(N.card : ℤ) := by
        calc ∑ x ∈ N, signInt (D.negative x.1) = ∑ _x ∈ N, (-1 : ℤ) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              simp only [N, Finset.mem_filter] at hx
              simp [signInt, hx.2]
          _ = -(N.card : ℤ) := by simp
      rw [hP, hN, ← sub_eq_add_neg]
      have hcP : P.card = Fintype.card {o : D.Object // D.exponents o = m ∧ D.negative o = false} := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨⟨o, ho⟩, h⟩ => ⟨o, ho, (Finset.mem_filter.mp h).2⟩
            invFun := fun ⟨o, ho, hn⟩ => ⟨⟨o, ho⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
      have hcN : N.card = Fintype.card {o : D.Object // D.exponents o = m ∧ D.negative o = true} := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨⟨o, ho⟩, h⟩ => ⟨o, ho, (Finset.mem_filter.mp h).2⟩
            invFun := fun ⟨o, ho, hn⟩ => ⟨⟨o, ho⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [hcP, hcN]
    have hcard : Fintype.card {o : D.Object // D.exponents o = m ∧ D.negative o = false} =
        Fintype.card {o : D.Object // D.exponents o = m ∧ D.negative o = true} := by
      have := hzero m
      rw [hsplit] at this
      omega
    exact ⟨Fintype.equivOfCardEq hcard⟩
  let e : ∀ m : KimStantonMonomial,
      {o : D.Object // D.exponents o = m ∧ D.negative o = false} ≃
      {o : D.Object // D.exponents o = m ∧ D.negative o = true} :=
    fun m => Classical.choice (hex m)
  let partner : D.Object → D.Object := fun o =>
    if h : D.negative o = false then
      (e (D.exponents o) ⟨o, rfl, h⟩).1
    else
      ((e (D.exponents o)).symm ⟨o, rfl, by cases hd : D.negative o <;> simp_all⟩).1
  have hpos : ∀ o (h : D.negative o = false),
      partner o = (e (D.exponents o) ⟨o, rfl, h⟩).1 := fun o h => by
    simp [partner, h]
  have hneg : ∀ o (h : D.negative o = true),
      partner o = ((e (D.exponents o)).symm ⟨o, rfl, h⟩).1 := fun o h => by
    simp [partner, h]
  refine ⟨partner, ?_, ?_⟩
  · intro o
    cases hd : D.negative o
    · rw [hpos o hd]
      set y := e (D.exponents o) ⟨o, rfl, hd⟩
      have hy1 : D.exponents y.1 = D.exponents o := y.2.1
      have hy2 : D.negative y.1 = true := y.2.2
      rw [hneg y.1 hy2]
      have hpair : ∀ (m : KimStantonMonomial) (hm : D.exponents y.1 = m)
          (hy2' : D.negative y.1 = true),
          ((e m).symm ⟨y.1, hm, hy2'⟩).1 = ((e (D.exponents o)).symm ⟨y.1, hy1, hy2⟩).1 := by
        intro m hm hy2'
        have hmo : m = D.exponents o := hm.symm.trans hy1
        subst hmo; rfl
      rw [hpair (D.exponents y.1) rfl hy2]
      have heq : (⟨y.1, hy1, hy2⟩ : {u : D.Object // D.exponents u = D.exponents o ∧ D.negative u = true}) = y := rfl
      rw [heq]
      simp [y]
    · rw [hneg o hd]
      set x := (e (D.exponents o)).symm ⟨o, rfl, hd⟩
      have hx1 : D.exponents x.1 = D.exponents o := x.2.1
      have hx2 : D.negative x.1 = false := x.2.2
      rw [hpos x.1 hx2]
      have hpair : ∀ (m : KimStantonMonomial) (hm : D.exponents x.1 = m)
          (hx2' : D.negative x.1 = false),
          (e m ⟨x.1, hm, hx2'⟩).1 = (e (D.exponents o) ⟨x.1, hx1, hx2⟩).1 := by
        intro m hm hx2'
        have hmo : m = D.exponents o := hm.symm.trans hx1
        subst hmo; rfl
      rw [hpair (D.exponents x.1) rfl hx2]
      have heq : (⟨x.1, hx1, hx2⟩ : {u : D.Object // D.exponents u = D.exponents o ∧ D.negative u = false}) = x := rfl
      rw [heq]
      simp [x]
  · intro o
    cases hd : D.negative o
    · rw [hpos o hd]
      exact ⟨(e (D.exponents o) ⟨o, rfl, hd⟩).2.1, by
        rw [(e (D.exponents o) ⟨o, rfl, hd⟩).2.2]; rfl⟩
    · rw [hneg o hd]
      exact ⟨((e (D.exponents o)).symm ⟨o, rfl, hd⟩).2.1, by
        rw [((e (D.exponents o)).symm ⟨o, rfl, hd⟩).2.2]; rfl⟩

private lemma prod_shift (f : ℕ → MVPS) (n : ℕ) :
    (∏ j ∈ Finset.range (n + 1), f j) = f 0 * ∏ j ∈ Finset.range n, f (j + 1) := by
  rw [Finset.prod_range_succ']
  ring

private lemma monomial_A_mul_q (k : ℕ) :
    MvPowerSeries.monomial (toFS (kimStantonA (k + 1))) (1 : ℤ) =
      MvPowerSeries.monomial (toFS (kimStantonA 0)) (1 : ℤ) *
      MvPowerSeries.monomial (toFS (kimStantonQ (k + 1))) (1 : ℤ) := by
  rw [MvPowerSeries.monomial_mul_monomial, one_mul, ← toFS_add]
  have h : kimStantonA (k + 1) = kimStantonA 0 + kimStantonQ (k + 1) := by
    funext i; fin_cases i <;> simp [kimStantonA, kimStantonQ]
  rw [h]

private lemma monomial_C_mul_q (k : ℕ) :
    MvPowerSeries.monomial (toFS (kimStantonC (k + 1))) (1 : ℤ) =
      MvPowerSeries.monomial (toFS (kimStantonC 0)) (1 : ℤ) *
      MvPowerSeries.monomial (toFS (kimStantonQ (k + 1))) (1 : ℤ) := by
  rw [MvPowerSeries.monomial_mul_monomial, one_mul, ← toFS_add]
  have h : kimStantonC (k + 1) = kimStantonC 0 + kimStantonQ (k + 1) := by
    funext i; fin_cases i <;> simp [kimStantonC, kimStantonQ]
  rw [h]

private lemma isUnit_finset_prod {ι : Type*} (s : Finset ι) (f : ι → MVPS)
    (hf : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsUnit (fun _ _ => IsUnit.mul) isUnit_one hf

private lemma signed_shifts_proof (n : ℕ) : kimStantonSignedShifts n := by
  unfold kimStantonSignedShifts
  dsimp only
  set F := kimStantonPartitions
  set geomC := kimStantonPart (kimStantonC 0)
  set geomCq := kimStantonPart (kimStantonC 1)
  set markA := kimStantonMarker (kimStantonA 0)
  set markAq := kimStantonMarker (kimStantonA 1)
  set A := kimStantonSingleton (kimStantonA 0)
  set C := kimStantonSingleton (kimStantonC 0)
  have hF : ∀ m a c, HasFinFibers (F m a c) := fun m a c => hasFinFibers_partitions m a c
  have hgc : HasFinFibers geomC := hasFinFibers_part (kimStantonC_ne_zero 0)
  have hgcq : HasFinFibers geomCq := hasFinFibers_part (kimStantonC_ne_zero 1)
  have hgeom : HasFinFibers (kimStantonMultiply geomC geomCq) := hasFinFibers_mul hgc hgcq
  have hmA : HasFinFibers markA := hasFinFibers_marker _
  have hmAq : HasFinFibers markAq := hasFinFibers_marker _
  have hA : HasFinFibers A := hasFinFibers_singleton _
  have hC : HasFinFibers C := hasFinFibers_singleton _
  set PQ : MVPS := ∏ j ∈ Finset.range (n + 1), factor (kimStantonQ (j + 1))
  set PQ' : MVPS := ∏ j ∈ Finset.range n, factor (kimStantonQ (j + 1))
  set PC : MVPS := ∏ j ∈ Finset.range (n + 2), factor (kimStantonC j)
  set PC1 : MVPS := ∏ j ∈ Finset.range (n + 1), factor (kimStantonC (j + 1))
  set PC2 : MVPS := ∏ j ∈ Finset.range n, factor (kimStantonC (j + 2))
  set PA1 : MVPS := ∏ j ∈ Finset.range n, factor (kimStantonA (j + 1))
  have hPQ_eq : PQ = PQ' * factor (kimStantonQ (n + 1)) := Finset.prod_range_succ _ n
  have hPC_eq1 : PC = factor (kimStantonC 0) * PC1 := prod_shift (fun j => factor (kimStantonC j)) (n + 1)
  have hPC1_eq : PC1 = factor (kimStantonC 1) * PC2 := prod_shift (fun j => factor (kimStantonC (j + 1))) n
  have hPC_eq2 : PC = (∏ j ∈ Finset.range (n + 1), factor (kimStantonC j)) * factor (kimStantonC (n + 1)) :=
    Finset.prod_range_succ _ (n + 1)
  have hD_unit : IsUnit (PQ * PC) := by
    refine IsUnit.mul ?_ ?_
    · exact isUnit_finset_prod _ _ fun j _ => isUnit_factor (kimStantonQ_ne_zero (j + 1) (Nat.succ_pos j))
    · exact isUnit_finset_prod _ _ fun j _ => isUnit_factor (kimStantonC_ne_zero j)
  have hcancel : ∀ x y : MVPS, (PQ * PC) * x = (PQ * PC) * y → x = y := fun x y h =>
    hD_unit.mul_left_cancel h
  have hF_eval : ∀ m a c,
      (∏ j ∈ Finset.range m, factor (kimStantonQ (j + 1))) *
      (∏ j ∈ Finset.range m, factor (kimStantonC (j + c))) *
      gf (F m a c) = ∏ j ∈ Finset.range m, factor (kimStantonA (j + a)) := by
    intro m a c
    rw [← Finset.prod_mul_distrib]
    exact factor_prod_mul_gf_partitions m a c
  have hD_F11 : (PQ * PC) * gf (F (n + 1) 1 1) =
      factor (kimStantonC 0) * PA1 * factor (kimStantonA (n + 1)) := by
    have h1 : PQ * PC1 * gf (F (n + 1) 1 1) = PA1 * factor (kimStantonA (n + 1)) := by
      simpa [PQ, PC1, PA1, Finset.prod_range_succ] using hF_eval (n + 1) 1 1
    calc (PQ * PC) * gf (F (n + 1) 1 1)
        = factor (kimStantonC 0) * (PQ * PC1 * gf (F (n + 1) 1 1)) := by rw [hPC_eq1]; ring
      _ = factor (kimStantonC 0) * (PA1 * factor (kimStantonA (n + 1))) := by rw [h1]
      _ = factor (kimStantonC 0) * PA1 * factor (kimStantonA (n + 1)) := by ring
  have hD_F00 : (PQ * PC) * gf (F (n + 1) 0 0) =
      factor (kimStantonC (n + 1)) * factor (kimStantonA 0) * PA1 := by
    have h1 := hF_eval (n + 1) 0 0
    have h2 : (∏ j ∈ Finset.range (n + 1), factor (kimStantonA (j + 0))) =
        factor (kimStantonA 0) * PA1 := by
      simpa [PA1] using prod_shift (fun j => factor (kimStantonA j)) n
    rw [h2] at h1
    calc (PQ * PC) * gf (F (n + 1) 0 0)
        = factor (kimStantonC (n + 1)) *
            (PQ * (∏ j ∈ Finset.range (n + 1), factor (kimStantonC j)) * gf (F (n + 1) 0 0)) := by
          rw [hPC_eq2]; ring
      _ = factor (kimStantonC (n + 1)) * (factor (kimStantonA 0) * PA1) := by
          simpa [PQ] using congrArg (factor (kimStantonC (n + 1)) * ·) h1
      _ = factor (kimStantonC (n + 1)) * factor (kimStantonA 0) * PA1 := by ring
  have hD_F01 : (PQ * PC) * gf (F (n + 1) 0 1) =
      factor (kimStantonC 0) * factor (kimStantonA 0) * PA1 := by
    have h1 := hF_eval (n + 1) 0 1
    have h2 : (∏ j ∈ Finset.range (n + 1), factor (kimStantonA (j + 0))) =
        factor (kimStantonA 0) * PA1 := by
      simpa [PA1] using prod_shift (fun j => factor (kimStantonA j)) n
    rw [h2] at h1
    calc (PQ * PC) * gf (F (n + 1) 0 1)
        = factor (kimStantonC 0) * (PQ * PC1 * gf (F (n + 1) 0 1)) := by rw [hPC_eq1]; ring
      _ = factor (kimStantonC 0) * (factor (kimStantonA 0) * PA1) := by
          simpa [PQ, PC1] using congrArg (factor (kimStantonC 0) * ·) h1
      _ = factor (kimStantonC 0) * factor (kimStantonA 0) * PA1 := by ring
  have hD_geomF12 : (PQ * PC) * (gf geomC * gf geomCq * gf (F n 1 2)) =
      factor (kimStantonQ (n + 1)) * PA1 := by
    have h1 := hF_eval n 1 2
    have hgc0 := factor_mul_gf_part (kimStantonC_ne_zero 0)
    have hgc1 := factor_mul_gf_part (kimStantonC_ne_zero 1)
    calc (PQ * PC) * (gf geomC * gf geomCq * gf (F n 1 2))
        = factor (kimStantonQ (n + 1)) *
          (factor (kimStantonC 0) * gf geomC) *
          (factor (kimStantonC 1) * gf geomCq) *
          (PQ' * PC2 * gf (F n 1 2)) := by
          rw [hPQ_eq, hPC_eq1, hPC1_eq]; ring
      _ = factor (kimStantonQ (n + 1)) * 1 * 1 * PA1 := by rw [hgc0, hgc1, h1]
      _ = factor (kimStantonQ (n + 1)) * PA1 := by ring
  have hD_geomCF11 : (PQ * PC) * (gf geomC * gf (F n 1 1)) =
      factor (kimStantonQ (n + 1)) * factor (kimStantonC (n + 1)) * PA1 := by
    have h1 := hF_eval n 1 1
    have hgc0 := factor_mul_gf_part (kimStantonC_ne_zero 0)
    have hPC1' : PC1 = (∏ j ∈ Finset.range n, factor (kimStantonC (j + 1))) * factor (kimStantonC (n + 1)) :=
      Finset.prod_range_succ _ n
    calc (PQ * PC) * (gf geomC * gf (F n 1 1))
        = factor (kimStantonQ (n + 1)) * factor (kimStantonC (n + 1)) *
          (factor (kimStantonC 0) * gf geomC) *
          (PQ' * (∏ j ∈ Finset.range n, factor (kimStantonC (j + 1))) * gf (F n 1 1)) := by
          rw [hPQ_eq, hPC_eq1, hPC1']; ring
      _ = factor (kimStantonQ (n + 1)) * factor (kimStantonC (n + 1)) * 1 * PA1 := by rw [hgc0, h1]
      _ = factor (kimStantonQ (n + 1)) * factor (kimStantonC (n + 1)) * PA1 := by ring
  have hD_markAqGeomF22 : (PQ * PC) * (gf markAq * (gf geomC * gf geomCq * gf (F n 2 2))) =
      factor (kimStantonQ (n + 1)) * PA1 * factor (kimStantonA (n + 1)) := by
    have h1 := hF_eval n 2 2
    have hgc0 := factor_mul_gf_part (kimStantonC_ne_zero 0)
    have hgc1 := factor_mul_gf_part (kimStantonC_ne_zero 1)
    have hmAq' : gf markAq = factor (kimStantonA 1) := gf_marker
    have hPA : factor (kimStantonA 1) * (∏ j ∈ Finset.range n, factor (kimStantonA (j + 2))) =
        PA1 * factor (kimStantonA (n + 1)) := by
      have hl : factor (kimStantonA 1) * (∏ j ∈ Finset.range n, factor (kimStantonA (j + 2))) =
          ∏ j ∈ Finset.range (n + 1), factor (kimStantonA (j + 1)) :=
        (prod_shift (fun j => factor (kimStantonA (j + 1))) n).symm
      rw [hl, Finset.prod_range_succ]
    calc (PQ * PC) * (gf markAq * (gf geomC * gf geomCq * gf (F n 2 2)))
        = factor (kimStantonQ (n + 1)) *
          (factor (kimStantonC 0) * gf geomC) *
          (factor (kimStantonC 1) * gf geomCq) *
          (factor (kimStantonA 1) * (PQ' * PC2 * gf (F n 2 2))) := by
          rw [hPQ_eq, hPC_eq1, hPC1_eq, hmAq']; ring
      _ = factor (kimStantonQ (n + 1)) * 1 * 1 *
          (factor (kimStantonA 1) * (∏ j ∈ Finset.range n, factor (kimStantonA (j + 2)))) := by
          rw [hgc0, hgc1, h1]
      _ = factor (kimStantonQ (n + 1)) * PA1 * factor (kimStantonA (n + 1)) := by rw [hPA]; ring
  set mA0 := MvPowerSeries.monomial (toFS (kimStantonA 0)) (1 : ℤ)
  set mC0 := MvPowerSeries.monomial (toFS (kimStantonC 0)) (1 : ℤ)
  set mQn := MvPowerSeries.monomial (toFS (kimStantonQ (n + 1))) (1 : ℤ)
  have hfA0 : factor (kimStantonA 0) = 1 - mA0 := rfl
  have hfC0 : factor (kimStantonC 0) = 1 - mC0 := rfl
  have hfQn : factor (kimStantonQ (n + 1)) = 1 - mQn := rfl
  have hfAn : factor (kimStantonA (n + 1)) = 1 - mA0 * mQn := by
    unfold factor
    rw [monomial_A_mul_q n]
  have hfCn : factor (kimStantonC (n + 1)) = 1 - mC0 * mQn := by
    unfold factor
    rw [monomial_C_mul_q n]
  refine ⟨?_, ?_, ?_⟩
  · refine pairs_of_gf_eq
      (hasFinFibers_add (hF (n + 1) 1 1) (hasFinFibers_neg (hF (n + 1) 0 0)))
      (hasFinFibers_mul (hasFinFibers_add hA (hasFinFibers_neg hC)) (hasFinFibers_mul hgeom (hF n 1 2))) ?_
    rw [gf_add (hF (n + 1) 1 1) (hasFinFibers_neg (hF (n + 1) 0 0)), gf_neg,
        gf_mul (hasFinFibers_add hA (hasFinFibers_neg hC)) (hasFinFibers_mul hgeom (hF n 1 2)),
        gf_add hA (hasFinFibers_neg hC), gf_neg, gf_singleton, gf_singleton,
        gf_mul hgeom (hF n 1 2), gf_mul hgc hgcq]
    apply hcancel
    rw [mul_add, mul_neg, hD_F11, hD_F00]
    have hR : (PQ * PC) * ((mA0 + -mC0) * (gf geomC * gf geomCq * gf (F n 1 2))) =
        (mA0 + -mC0) * ((PQ * PC) * (gf geomC * gf geomCq * gf (F n 1 2))) := by ring
    rw [hR, hD_geomF12, hfA0, hfC0, hfQn, hfAn, hfCn]
    ring
  · refine pairs_of_gf_eq
      (hasFinFibers_add (hF (n + 1) 1 1) (hasFinFibers_neg (hF (n + 1) 0 0)))
      (hasFinFibers_add
        (hasFinFibers_mul hA (hasFinFibers_mul hgc (hF n 1 1)))
        (hasFinFibers_neg (hasFinFibers_mul hC (hasFinFibers_mul hmAq (hasFinFibers_mul hgeom (hF n 2 2)))))) ?_
    rw [gf_add (hF (n + 1) 1 1) (hasFinFibers_neg (hF (n + 1) 0 0)), gf_neg,
        gf_add (hasFinFibers_mul hA (hasFinFibers_mul hgc (hF n 1 1)))
          (hasFinFibers_neg (hasFinFibers_mul hC (hasFinFibers_mul hmAq (hasFinFibers_mul hgeom (hF n 2 2))))),
        gf_neg,
        gf_mul hA (hasFinFibers_mul hgc (hF n 1 1)), gf_mul hgc (hF n 1 1),
        gf_mul hC (hasFinFibers_mul hmAq (hasFinFibers_mul hgeom (hF n 2 2))),
        gf_mul hmAq (hasFinFibers_mul hgeom (hF n 2 2)),
        gf_mul hgeom (hF n 2 2), gf_mul hgc hgcq,
        gf_singleton, gf_singleton]
    apply hcancel
    rw [mul_add, mul_neg, hD_F11, hD_F00, mul_add, mul_neg]
    have hR1 : (PQ * PC) * (mA0 * (gf geomC * gf (F n 1 1))) =
        mA0 * ((PQ * PC) * (gf geomC * gf (F n 1 1))) := by ring
    have hR2 : (PQ * PC) * (mC0 * (gf markAq * (gf geomC * gf geomCq * gf (F n 2 2)))) =
        mC0 * ((PQ * PC) * (gf markAq * (gf geomC * gf geomCq * gf (F n 2 2)))) := by ring
    rw [hR1, hR2, hD_geomCF11, hD_markAqGeomF22, hfA0, hfC0, hfQn, hfAn, hfCn]
    ring
  · refine pairs_of_gf_eq
      (hasFinFibers_add (hF (n + 1) 0 1) (hasFinFibers_neg (hF (n + 1) 0 0)))
      (hasFinFibers_neg (hasFinFibers_mul hC (hasFinFibers_mul hmA (hasFinFibers_mul hgeom (hF n 1 2))))) ?_
    rw [gf_add (hF (n + 1) 0 1) (hasFinFibers_neg (hF (n + 1) 0 0)), gf_neg, gf_neg,
        gf_mul hC (hasFinFibers_mul hmA (hasFinFibers_mul hgeom (hF n 1 2))),
        gf_mul hmA (hasFinFibers_mul hgeom (hF n 1 2)),
        gf_mul hgeom (hF n 1 2), gf_mul hgc hgcq,
        gf_singleton, gf_marker]
    apply hcancel
    rw [mul_add, mul_neg, mul_neg, hD_F01, hD_F00]
    have hR : (PQ * PC) * (mC0 * (factor (kimStantonA 0) * (gf geomC * gf geomCq * gf (F n 1 2)))) =
        mC0 * factor (kimStantonA 0) * ((PQ * PC) * (gf geomC * gf geomCq * gf (F n 1 2))) := by ring
    rw [hR, hD_geomF12, hfA0, hfC0, hfQn, hfCn]
    ring

-- ============================================================
-- Part 2: PowerSeries shift identities and truncation matching
-- ============================================================

private lemma one_sub_c_mul_q_pow_ne_zero (k : ℕ) :
    1 - kimStantonVariable 1 * kimStantonVariable 2 ^ k ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) KS
  have h0 : (1 - MvPolynomial.X 1 * (MvPolynomial.X 2) ^ k : MvPolynomial (Fin 3) ℤ) = 0 := by
    apply hinj
    simpa [kimStantonVariable, map_sub, map_one, map_mul, map_pow] using h
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℤ))) h0
  simp at hev

private lemma one_sub_q_pow_succ_ne_zero (k : ℕ) :
    1 - kimStantonVariable 2 ^ (k + 1) ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 3) ℤ) KS
  have h0 : (1 - (MvPolynomial.X 2) ^ (k + 1) : MvPolynomial (Fin 3) ℤ) = 0 := by
    apply hinj
    simpa [kimStantonVariable, map_sub, map_one, map_pow] using h
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (0 : ℤ))) h0
  simp at hev

private noncomputable def qPoch (u q : KS) (n : ℕ) : KS :=
  (Finset.range n).prod fun j => 1 - u * q ^ j

private lemma qPoch_succ (u q : KS) (n : ℕ) :
    qPoch u q (n + 1) = qPoch u q n * (1 - u * q ^ n) :=
  Finset.prod_range_succ _ n

private lemma qPoch_succ' (u q : KS) (n : ℕ) :
    qPoch u q (n + 1) = (1 - u) * qPoch (u * q) q n := by
  unfold qPoch
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_succ', mul_assoc]

private lemma series_coeff (A C q : KS) (n : ℕ) :
    PowerSeries.coeff n (kimStantonSeries A C q) =
      qPoch A q n / (qPoch q q n * qPoch C q n) := by
  simp [kimStantonSeries, qPoch]

private lemma series_constantCoeff (A C q : KS) :
    PowerSeries.constantCoeff (kimStantonSeries A C q) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, series_coeff]
  simp [qPoch]

private lemma series_constantCoeff_ne_zero (A C q : KS) :
    PowerSeries.constantCoeff (kimStantonSeries A C q) ≠ 0 := by
  rw [series_constantCoeff]; exact one_ne_zero

private lemma qPoch_q_ne_zero (n : ℕ) : qPoch (kimStantonVariable 2) (kimStantonVariable 2) n ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro j _
  rw [← pow_succ']
  exact one_sub_q_pow_succ_ne_zero j

private lemma qPoch_c_ne_zero (k n : ℕ) :
    qPoch (kimStantonVariable 1 * kimStantonVariable 2 ^ k) (kimStantonVariable 2) n ≠ 0 := by
  unfold qPoch
  rw [Finset.prod_ne_zero_iff]
  intro j _
  rw [mul_assoc, ← pow_add]
  exact one_sub_c_mul_q_pow_ne_zero (k + j)

private lemma coeff_C_mul_X_mul_succ (r : KS) (f : KSPS) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.C r * PowerSeries.X * f) =
      r * PowerSeries.coeff n f := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

private lemma series_shift1 (A : KS) (k : ℕ) :
    kimStantonSeries (A * kimStantonVariable 2)
      ((kimStantonVariable 1 * kimStantonVariable 2 ^ k) * kimStantonVariable 2)
      (kimStantonVariable 2) -
    kimStantonSeries A (kimStantonVariable 1 * kimStantonVariable 2 ^ k) (kimStantonVariable 2) =
      PowerSeries.C ((A - kimStantonVariable 1 * kimStantonVariable 2 ^ k) /
        ((1 - kimStantonVariable 1 * kimStantonVariable 2 ^ k) *
         (1 - (kimStantonVariable 1 * kimStantonVariable 2 ^ k) * kimStantonVariable 2))) *
      PowerSeries.X *
      kimStantonSeries (A * kimStantonVariable 2)
        ((kimStantonVariable 1 * kimStantonVariable 2 ^ k) * kimStantonVariable 2 ^ 2)
        (kimStantonVariable 2) := by
  set q := kimStantonVariable 2
  set C := kimStantonVariable 1 * q ^ k
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, series_constantCoeff]
  | succ n =>
    rw [map_sub, coeff_C_mul_X_mul_succ, series_coeff, series_coeff, series_coeff]
    have hqn : qPoch q q n ≠ 0 := qPoch_q_ne_zero n
    have h1qn : 1 - q * q ^ n ≠ 0 := by
      rw [← pow_succ']; exact one_sub_q_pow_succ_ne_zero n
    have hC0 : 1 - C ≠ 0 := one_sub_c_mul_q_pow_ne_zero k
    have hC1 : 1 - C * q ≠ 0 := by
      simpa [C, mul_assoc, pow_succ] using one_sub_c_mul_q_pow_ne_zero (k + 1)
    have hCn : 1 - C * q ^ (n + 1) ≠ 0 := by
      simpa [C, mul_assoc, ← pow_add] using one_sub_c_mul_q_pow_ne_zero (k + (n + 1))
    have hCq2 : qPoch (C * q ^ 2) q n ≠ 0 := by
      have : C * q ^ 2 = kimStantonVariable 1 * q ^ (k + 2) := by
        simp [C, mul_assoc, pow_add]
      rw [this]; exact qPoch_c_ne_zero (k + 2) n
    have hAq : qPoch (A * q) q (n + 1) = qPoch (A * q) q n * (1 - A * q ^ (n + 1)) := by
      rw [qPoch_succ]; ring
    have hA0 : qPoch A q (n + 1) = (1 - A) * qPoch (A * q) q n := qPoch_succ' A q n
    have hqq : qPoch q q (n + 1) = qPoch q q n * (1 - q * q ^ n) := qPoch_succ q q n
    have hCq : qPoch (C * q) q (n + 1) = (1 - C * q) * qPoch (C * q ^ 2) q n := by
      rw [qPoch_succ']; ring
    have hCC : qPoch C q (n + 1) = (1 - C) * (1 - C * q) * qPoch (C * q ^ 2) q n / (1 - C * q ^ (n + 1)) := by
      have h1 : qPoch C q (n + 1) * (1 - C * q ^ (n + 1)) = qPoch C q (n + 2) :=
        (qPoch_succ C q (n + 1)).symm
      have h2 : qPoch C q (n + 2) = (1 - C) * (1 - C * q) * qPoch (C * q ^ 2) q n := by
        rw [qPoch_succ', qPoch_succ']; ring
      rw [eq_div_iff hCn, h1, h2]
    rw [hAq, hA0, hqq, hCq, hCC]
    field_simp
    ring

private lemma series_shift2 (A : KS) (k : ℕ) :
    kimStantonSeries (A * kimStantonVariable 2)
      ((kimStantonVariable 1 * kimStantonVariable 2 ^ k) * kimStantonVariable 2)
      (kimStantonVariable 2) -
    kimStantonSeries A (kimStantonVariable 1 * kimStantonVariable 2 ^ k) (kimStantonVariable 2) =
      PowerSeries.C (A / (1 - kimStantonVariable 1 * kimStantonVariable 2 ^ k)) * PowerSeries.X *
        kimStantonSeries (A * kimStantonVariable 2)
          ((kimStantonVariable 1 * kimStantonVariable 2 ^ k) * kimStantonVariable 2)
          (kimStantonVariable 2) -
      PowerSeries.C ((kimStantonVariable 1 * kimStantonVariable 2 ^ k) * (1 - A * kimStantonVariable 2) /
        ((1 - kimStantonVariable 1 * kimStantonVariable 2 ^ k) *
         (1 - (kimStantonVariable 1 * kimStantonVariable 2 ^ k) * kimStantonVariable 2))) *
        PowerSeries.X *
        kimStantonSeries (A * kimStantonVariable 2 ^ 2)
          ((kimStantonVariable 1 * kimStantonVariable 2 ^ k) * kimStantonVariable 2 ^ 2)
          (kimStantonVariable 2) := by
  rw [series_shift1 A k]
  set q := kimStantonVariable 2
  set C := kimStantonVariable 1 * q ^ k
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [map_sub, coeff_C_mul_X_mul_succ, coeff_C_mul_X_mul_succ, coeff_C_mul_X_mul_succ,
      series_coeff, series_coeff, series_coeff]
    have hqn : qPoch q q n ≠ 0 := qPoch_q_ne_zero n
    have hC0 : 1 - C ≠ 0 := one_sub_c_mul_q_pow_ne_zero k
    have hC1 : 1 - C * q ≠ 0 := by
      simpa [C, mul_assoc, pow_succ] using one_sub_c_mul_q_pow_ne_zero (k + 1)
    have hCn : 1 - C * q ^ (n + 1) ≠ 0 := by
      simpa [C, mul_assoc, ← pow_add] using one_sub_c_mul_q_pow_ne_zero (k + (n + 1))
    have hCq2 : qPoch (C * q ^ 2) q n ≠ 0 := by
      have : C * q ^ 2 = kimStantonVariable 1 * q ^ (k + 2) := by
        simp [C, mul_assoc, pow_add]
      rw [this]; exact qPoch_c_ne_zero (k + 2) n
    have hCq1 : qPoch (C * q) q n = (1 - C * q) * qPoch (C * q ^ 2) q n / (1 - C * q ^ (n + 1)) := by
      have h1 : qPoch (C * q) q n * (1 - C * q ^ (n + 1)) = qPoch (C * q) q (n + 1) := by
        rw [qPoch_succ]; ring
      have h2 : qPoch (C * q) q (n + 1) = (1 - C * q) * qPoch (C * q ^ 2) q n := by
        rw [qPoch_succ']; ring
      rw [eq_div_iff hCn, h1, h2]
    have hAq2 : (1 - A * q) * qPoch (A * q ^ 2) q n = qPoch (A * q) q n * (1 - A * q ^ (n + 1)) := by
      have h1 : (1 - A * q) * qPoch (A * q ^ 2) q n = qPoch (A * q) q (n + 1) := by
        rw [qPoch_succ']; ring
      rw [h1, qPoch_succ]; ring
    have hterm : C * (1 - A * q) / ((1 - C) * (1 - C * q)) *
          (qPoch (A * q ^ 2) q n / (qPoch q q n * qPoch (C * q ^ 2) q n)) =
        C * (qPoch (A * q) q n * (1 - A * q ^ (n + 1))) /
          ((1 - C) * (1 - C * q) * (qPoch q q n * qPoch (C * q ^ 2) q n)) := by
      rw [← hAq2]; field_simp
    rw [hCq1, hterm]
    field_simp
    ring

private lemma series_shift3 (A : KS) (k : ℕ) :
    kimStantonSeries A ((kimStantonVariable 1 * kimStantonVariable 2 ^ k) * kimStantonVariable 2)
      (kimStantonVariable 2) -
    kimStantonSeries A (kimStantonVariable 1 * kimStantonVariable 2 ^ k) (kimStantonVariable 2) =
      -(PowerSeries.C ((kimStantonVariable 1 * kimStantonVariable 2 ^ k) * (1 - A) /
          ((1 - kimStantonVariable 1 * kimStantonVariable 2 ^ k) *
           (1 - (kimStantonVariable 1 * kimStantonVariable 2 ^ k) * kimStantonVariable 2))) *
        PowerSeries.X *
        kimStantonSeries (A * kimStantonVariable 2)
          ((kimStantonVariable 1 * kimStantonVariable 2 ^ k) * kimStantonVariable 2 ^ 2)
          (kimStantonVariable 2)) := by
  set q := kimStantonVariable 2
  set C := kimStantonVariable 1 * q ^ k
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff, series_constantCoeff]
  | succ n =>
    rw [map_sub, map_neg, coeff_C_mul_X_mul_succ, series_coeff, series_coeff, series_coeff]
    have hqn : qPoch q q n ≠ 0 := qPoch_q_ne_zero n
    have h1qn : 1 - q * q ^ n ≠ 0 := by
      rw [← pow_succ']; exact one_sub_q_pow_succ_ne_zero n
    have hC0 : 1 - C ≠ 0 := one_sub_c_mul_q_pow_ne_zero k
    have hC1 : 1 - C * q ≠ 0 := by
      simpa [C, mul_assoc, pow_succ] using one_sub_c_mul_q_pow_ne_zero (k + 1)
    have hCn : 1 - C * q ^ (n + 1) ≠ 0 := by
      simpa [C, mul_assoc, ← pow_add] using one_sub_c_mul_q_pow_ne_zero (k + (n + 1))
    have hCq2 : qPoch (C * q ^ 2) q n ≠ 0 := by
      have : C * q ^ 2 = kimStantonVariable 1 * q ^ (k + 2) := by
        simp [C, mul_assoc, pow_add]
      rw [this]; exact qPoch_c_ne_zero (k + 2) n
    have hA0 : qPoch A q (n + 1) = (1 - A) * qPoch (A * q) q n := qPoch_succ' A q n
    have hqq : qPoch q q (n + 1) = qPoch q q n * (1 - q * q ^ n) := qPoch_succ q q n
    have hCq : qPoch (C * q) q (n + 1) = (1 - C * q) * qPoch (C * q ^ 2) q n := by
      rw [qPoch_succ']; ring
    have hCC : qPoch C q (n + 1) = (1 - C) * (1 - C * q) * qPoch (C * q ^ 2) q n / (1 - C * q ^ (n + 1)) := by
      have h1 : qPoch C q (n + 1) * (1 - C * q ^ (n + 1)) = qPoch C q (n + 2) :=
        (qPoch_succ C q (n + 1)).symm
      have h2 : qPoch C q (n + 2) = (1 - C) * (1 - C * q) * qPoch (C * q ^ 2) q n := by
        rw [qPoch_succ', qPoch_succ']; ring
      rw [eq_div_iff hCn, h1, h2]
    rw [hA0, hqq, hCq, hCC]
    field_simp
    ring

private lemma inv_coeff_eq_of_coeff_eq {A B : KSPS} {N : ℕ}
    (hA0 : PowerSeries.constantCoeff A = 1)
    (hAB : ∀ m ≤ N, PowerSeries.coeff m A = PowerSeries.coeff m B) :
    ∀ m ≤ N, PowerSeries.coeff m A⁻¹ = PowerSeries.coeff m B⁻¹ := by
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← hAB 0 (Nat.zero_le N),
      PowerSeries.coeff_zero_eq_constantCoeff, hA0]
  have hAA : A * A⁻¹ = 1 := PowerSeries.mul_inv_cancel A (by rw [hA0]; exact one_ne_zero)
  have hBB : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B (by rw [hB0]; exact one_ne_zero)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    cases m with
    | zero =>
      have h1 := congrArg (PowerSeries.coeff 0) hAA
      have h2 := congrArg (PowerSeries.coeff 0) hBB
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_one, hA0, hB0, one_mul] at h1 h2
      rw [PowerSeries.coeff_zero_eq_constantCoeff, h1, h2]
    | succ m =>
      have h1 := congrArg (PowerSeries.coeff (m + 1)) hAA
      have h2 := congrArg (PowerSeries.coeff (m + 1)) hBB
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero m)),
        PowerSeries.coeff_mul] at h1 h2
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h1 h2
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hA0, hB0, one_mul] at h1 h2
      have hsum : (∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff (k + 1) A * PowerSeries.coeff (m + 1 - (k + 1)) A⁻¹) =
          (∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff (k + 1) B * PowerSeries.coeff (m + 1 - (k + 1)) B⁻¹) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [hAB (k + 1) (by omega), ih (m + 1 - (k + 1)) (by omega) (by omega)]
      rw [hsum] at h1
      linear_combination h1 - h2

private lemma trunc_coeff_eq (level arch : ℕ → KS) (U : ℕ → KSPS)
    (hU0 : ∀ i, PowerSeries.constantCoeff (U i) = 1)
    (hU : ∀ i, U i = (1 - PowerSeries.C (level i) * PowerSeries.X -
      PowerSeries.C (arch i) * PowerSeries.X * U (i + 1))⁻¹) :
    ∀ depth i n, n ≤ depth →
      PowerSeries.coeff n (kimStantonTruncation level arch depth i) = PowerSeries.coeff n (U i) := by
  intro depth
  induction depth with
  | zero =>
    intro i n hn
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst hn0
    simp [kimStantonTruncation, PowerSeries.coeff_zero_eq_constantCoeff, hU0 i]
  | succ depth ih =>
    intro i n hn
    rw [kimStantonTruncation, hU i]
    refine inv_coeff_eq_of_coeff_eq ?_ ?_ n hn
    · simp
    · intro m hm
      cases m with
      | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
      | succ m =>
        rw [map_sub, map_sub, map_sub, map_sub, coeff_C_mul_X_mul_succ, coeff_C_mul_X_mul_succ,
          ih (i + 1) m (by omega)]

private lemma ps_inv_eq_of_mul_eq_one {A B : KSPS}
    (hA0 : PowerSeries.constantCoeff A = 1) (h : A * B = 1) : B = A⁻¹ := by
  have hAu : PowerSeries.constantCoeff A ≠ 0 := by rw [hA0]; exact one_ne_zero
  calc B = 1 * B := (one_mul B).symm
    _ = (A⁻¹ * A) * B := by rw [PowerSeries.inv_mul_cancel A hAu]
    _ = A⁻¹ * (A * B) := by rw [mul_assoc]
    _ = A⁻¹ * 1 := by rw [h]
    _ = A⁻¹ := mul_one _

private lemma part2_proof :
    let a := kimStantonVariable 0
    let c := kimStantonVariable 1
    let q := kimStantonVariable 2
    let d := fun i : ℕ => 1 - c * q ^ i
    let level := fun i : ℕ => a * q ^ i / d i
    let archT := fun i : ℕ => (a * q ^ (i + 1) - 1) * c * q ^ i / (d i * d (i + 1))
    let archS := fun i : ℕ =>
      if i % 2 = 0 then
        (a - c * q ^ (i / 2)) * q ^ (i / 2) / (d i * d (i + 1))
      else
        (a * q ^ ((i + 1) / 2) - 1) * c * q ^ i / (d i * d (i + 1))
    let common := kimStantonSeries (a * q) (c * q) q * (kimStantonSeries a c q)⁻¹
    ∀ n depth : ℕ, n ≤ depth →
      PowerSeries.coeff n (kimStantonTruncation level archT depth 0) = PowerSeries.coeff n common ∧
      PowerSeries.coeff n (kimStantonTruncation (fun _ => 0) archS depth 0) = PowerSeries.coeff n common := by
  intro a c q d level archT archS common n depth hnd
  let T : ℕ → KSPS := fun i =>
    kimStantonSeries (a * q ^ (i + 1)) (c * q ^ (i + 1)) q *
      (kimStantonSeries (a * q ^ i) (c * q ^ i) q)⁻¹
  have hT0 : ∀ i, PowerSeries.constantCoeff (T i) = 1 := by
    intro i
    have h1 := PowerSeries.mul_inv_cancel (kimStantonSeries (a * q ^ i) (c * q ^ i) q)
      (series_constantCoeff_ne_zero _ _ _)
    have hinv0 : PowerSeries.constantCoeff (kimStantonSeries (a * q ^ i) (c * q ^ i) q)⁻¹ = 1 := by
      have := congrArg PowerSeries.constantCoeff h1
      simp only [map_mul, series_constantCoeff, one_mul, map_one] at this
      exact this
    simp [T, map_mul, series_constantCoeff, hinv0]
  have hTrec : ∀ i, T i = (1 - PowerSeries.C (level i) * PowerSeries.X -
      PowerSeries.C (archT i) * PowerSeries.X * T (i + 1))⁻¹ := by
    intro i
    apply ps_inv_eq_of_mul_eq_one
    · simp
    · have hsh := series_shift2 (a * q ^ i) i
      change kimStantonSeries (a * q ^ i * q) (c * q ^ i * q) q -
          kimStantonSeries (a * q ^ i) (c * q ^ i) q =
        PowerSeries.C (a * q ^ i / (1 - c * q ^ i)) * PowerSeries.X *
          kimStantonSeries (a * q ^ i * q) (c * q ^ i * q) q -
        PowerSeries.C (c * q ^ i * (1 - a * q ^ i * q) / ((1 - c * q ^ i) * (1 - c * q ^ i * q))) *
          PowerSeries.X *
          kimStantonSeries (a * q ^ i * q ^ 2) (c * q ^ i * q ^ 2) q at hsh
      have ha1 : a * q ^ i * q = a * q ^ (i + 1) := by ring
      have hc1 : c * q ^ i * q = c * q ^ (i + 1) := by ring
      have ha2 : a * q ^ i * q ^ 2 = a * q ^ (i + 2) := by ring
      have hc2 : c * q ^ i * q ^ 2 = c * q ^ (i + 2) := by ring
      have harch : -(c * q ^ i * (1 - a * q ^ (i + 1)) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1)))) =
          archT i := by
        dsimp only [archT, d]; ring
      rw [ha1, hc1, ha2, hc2] at hsh
      set F0 := kimStantonSeries (a * q ^ i) (c * q ^ i) q
      set F1 := kimStantonSeries (a * q ^ (i + 1)) (c * q ^ (i + 1)) q
      set F2 := kimStantonSeries (a * q ^ (i + 2)) (c * q ^ (i + 2)) q
      have hF0 : F0 * F0⁻¹ = 1 := PowerSeries.mul_inv_cancel F0 (series_constantCoeff_ne_zero _ _ _)
      have hF1' : F1⁻¹ * F1 = 1 := PowerSeries.inv_mul_cancel F1 (series_constantCoeff_ne_zero _ _ _)
      have hmul : (1 - PowerSeries.C (level i) * PowerSeries.X -
            PowerSeries.C (archT i) * PowerSeries.X * (F2 * F1⁻¹)) * F1 = F0 := by
        have hC_arch : PowerSeries.C (archT i) =
            -PowerSeries.C (c * q ^ i * (1 - a * q ^ (i + 1)) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1)))) := by
          rw [← map_neg, harch]
        rw [sub_mul, sub_mul, one_mul, hC_arch]
        have h1 : (-PowerSeries.C (c * q ^ i * (1 - a * q ^ (i + 1)) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1)))) *
            PowerSeries.X * (F2 * F1⁻¹)) * F1 =
            -(PowerSeries.C (c * q ^ i * (1 - a * q ^ (i + 1)) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1)))) *
              PowerSeries.X * F2) := by
          calc _ = -(PowerSeries.C (c * q ^ i * (1 - a * q ^ (i + 1)) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1)))) *
              PowerSeries.X * F2) * (F1⁻¹ * F1) := by ring
            _ = _ := by rw [hF1', mul_one]
        rw [h1]
        have hlev : level i = a * q ^ i / (1 - c * q ^ i) := rfl
        rw [hlev]
        linear_combination hsh
      have hT1 : T (i + 1) = F2 * F1⁻¹ := by simp only [T, F1, F2]
      calc (1 - PowerSeries.C (level i) * PowerSeries.X -
              PowerSeries.C (archT i) * PowerSeries.X * T (i + 1)) * T i
          = ((1 - PowerSeries.C (level i) * PowerSeries.X -
              PowerSeries.C (archT i) * PowerSeries.X * (F2 * F1⁻¹)) * F1) * F0⁻¹ := by
            rw [hT1]; simp only [T, F0, F1]; ring
        _ = F0 * F0⁻¹ := by rw [hmul]
        _ = 1 := hF0
  let S : ℕ → KSPS := fun i =>
    if i % 2 = 0 then
      kimStantonSeries (a * q ^ (i / 2 + 1)) (c * q ^ (i + 1)) q *
        (kimStantonSeries (a * q ^ (i / 2)) (c * q ^ i) q)⁻¹
    else
      kimStantonSeries (a * q ^ ((i + 1) / 2)) (c * q ^ (i + 1)) q *
        (kimStantonSeries (a * q ^ ((i + 1) / 2)) (c * q ^ i) q)⁻¹
  have hS0 : ∀ i, PowerSeries.constantCoeff (S i) = 1 := by
    intro i
    dsimp only [S]
    split_ifs
    · have h1 := PowerSeries.mul_inv_cancel (kimStantonSeries (a * q ^ (i / 2)) (c * q ^ i) q)
        (series_constantCoeff_ne_zero _ _ _)
      have hinv0 : PowerSeries.constantCoeff (kimStantonSeries (a * q ^ (i / 2)) (c * q ^ i) q)⁻¹ = 1 := by
        have := congrArg PowerSeries.constantCoeff h1
        simp only [map_mul, series_constantCoeff, one_mul, map_one] at this
        exact this
      simp [map_mul, series_constantCoeff, hinv0]
    · have h1 := PowerSeries.mul_inv_cancel (kimStantonSeries (a * q ^ ((i + 1) / 2)) (c * q ^ i) q)
        (series_constantCoeff_ne_zero _ _ _)
      have hinv0 : PowerSeries.constantCoeff (kimStantonSeries (a * q ^ ((i + 1) / 2)) (c * q ^ i) q)⁻¹ = 1 := by
        have := congrArg PowerSeries.constantCoeff h1
        simp only [map_mul, series_constantCoeff, one_mul, map_one] at this
        exact this
      simp [map_mul, series_constantCoeff, hinv0]
  have hSrec : ∀ i, S i = (1 - PowerSeries.C (0 : KS) * PowerSeries.X -
      PowerSeries.C (archS i) * PowerSeries.X * S (i + 1))⁻¹ := by
    intro i
    apply ps_inv_eq_of_mul_eq_one
    · simp
    · simp only [map_zero, zero_mul, sub_zero]
      by_cases hi : i % 2 = 0
      · have hi1 : (i + 1) % 2 ≠ 0 := by omega
        have hdiv : (i + 1 + 1) / 2 = i / 2 + 1 := by omega
        simp only [S, archS, ite_eq_left_iff.mpr (fun h => absurd hi h),
          ite_eq_right_iff.mpr (fun h => absurd h hi1), hdiv]
        set j := i / 2
        have h2j : i = 2 * j := by omega
        have hsh := series_shift1 (a * q ^ j) i
        change kimStantonSeries (a * q ^ j * q) (c * q ^ i * q) q -
            kimStantonSeries (a * q ^ j) (c * q ^ i) q =
          PowerSeries.C ((a * q ^ j - c * q ^ i) / ((1 - c * q ^ i) * (1 - c * q ^ i * q))) *
            PowerSeries.X *
            kimStantonSeries (a * q ^ j * q) (c * q ^ i * q ^ 2) q at hsh
        have ha1 : a * q ^ j * q = a * q ^ (j + 1) := by ring
        have hc1 : c * q ^ i * q = c * q ^ (i + 1) := by ring
        have hc2 : c * q ^ i * q ^ 2 = c * q ^ (i + 1 + 1) := by ring
        have hcoef : (a * q ^ j - c * q ^ i) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1))) =
            (a - c * q ^ j) * q ^ j / (d i * d (i + 1)) := by
          dsimp only [d]; rw [h2j]; ring
        rw [ha1, hc1, hc2, hcoef] at hsh
        set F0 := kimStantonSeries (a * q ^ j) (c * q ^ i) q
        set F1 := kimStantonSeries (a * q ^ (j + 1)) (c * q ^ (i + 1)) q
        set F2 := kimStantonSeries (a * q ^ (j + 1)) (c * q ^ (i + 1 + 1)) q
        have hF0 : F0 * F0⁻¹ = 1 := PowerSeries.mul_inv_cancel F0 (series_constantCoeff_ne_zero _ _ _)
        have hF1' : F1⁻¹ * F1 = 1 := PowerSeries.inv_mul_cancel F1 (series_constantCoeff_ne_zero _ _ _)
        have hmul : (1 - PowerSeries.C ((a - c * q ^ j) * q ^ j / (d i * d (i + 1))) *
            PowerSeries.X * (F2 * F1⁻¹)) * F1 = F0 := by
          rw [sub_mul, one_mul]
          have h1 : (PowerSeries.C ((a - c * q ^ j) * q ^ j / (d i * d (i + 1))) *
              PowerSeries.X * (F2 * F1⁻¹)) * F1 =
              PowerSeries.C ((a - c * q ^ j) * q ^ j / (d i * d (i + 1))) * PowerSeries.X * F2 := by
            calc _ = (PowerSeries.C ((a - c * q ^ j) * q ^ j / (d i * d (i + 1))) *
                PowerSeries.X * F2) * (F1⁻¹ * F1) := by ring
              _ = _ := by rw [hF1', mul_one]
          rw [h1]
          linear_combination hsh
        calc (1 - PowerSeries.C ((a - c * q ^ j) * q ^ j / (d i * d (i + 1))) *
                PowerSeries.X * (F2 * F1⁻¹)) * (F1 * F0⁻¹)
            = ((1 - PowerSeries.C ((a - c * q ^ j) * q ^ j / (d i * d (i + 1))) *
                PowerSeries.X * (F2 * F1⁻¹)) * F1) * F0⁻¹ := by ring
          _ = F0 * F0⁻¹ := by rw [hmul]
          _ = 1 := hF0
      · have hi1 : (i + 1) % 2 = 0 := by omega
        simp only [S, archS, ite_eq_right_iff.mpr (fun h => absurd h hi),
          ite_eq_left_iff.mpr (fun h => absurd hi1 h)]
        set j := (i + 1) / 2
        have hsh := series_shift3 (a * q ^ j) i
        change kimStantonSeries (a * q ^ j) (c * q ^ i * q) q -
            kimStantonSeries (a * q ^ j) (c * q ^ i) q =
          -(PowerSeries.C (c * q ^ i * (1 - a * q ^ j) / ((1 - c * q ^ i) * (1 - c * q ^ i * q))) *
            PowerSeries.X *
            kimStantonSeries (a * q ^ j * q) (c * q ^ i * q ^ 2) q) at hsh
        have ha1 : a * q ^ j * q = a * q ^ (j + 1) := by ring
        have hc1 : c * q ^ i * q = c * q ^ (i + 1) := by ring
        have hc2 : c * q ^ i * q ^ 2 = c * q ^ (i + 1 + 1) := by ring
        have hcoef : -(c * q ^ i * (1 - a * q ^ j) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1)))) =
            (a * q ^ j - 1) * c * q ^ i / (d i * d (i + 1)) := by
          dsimp only [d]; ring
        rw [ha1, hc1, hc2] at hsh
        set F0 := kimStantonSeries (a * q ^ j) (c * q ^ i) q
        set F1 := kimStantonSeries (a * q ^ j) (c * q ^ (i + 1)) q
        set F2 := kimStantonSeries (a * q ^ (j + 1)) (c * q ^ (i + 1 + 1)) q
        have hF0 : F0 * F0⁻¹ = 1 := PowerSeries.mul_inv_cancel F0 (series_constantCoeff_ne_zero _ _ _)
        have hF1' : F1⁻¹ * F1 = 1 := PowerSeries.inv_mul_cancel F1 (series_constantCoeff_ne_zero _ _ _)
        have hC_eq : PowerSeries.C ((a * q ^ j - 1) * c * q ^ i / (d i * d (i + 1))) =
            -PowerSeries.C (c * q ^ i * (1 - a * q ^ j) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1)))) := by
          rw [← map_neg, hcoef]
        have hmul : (1 - PowerSeries.C ((a * q ^ j - 1) * c * q ^ i / (d i * d (i + 1))) *
            PowerSeries.X * (F2 * F1⁻¹)) * F1 = F0 := by
          rw [sub_mul, one_mul, hC_eq]
          have h1 : (-PowerSeries.C (c * q ^ i * (1 - a * q ^ j) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1)))) *
              PowerSeries.X * (F2 * F1⁻¹)) * F1 =
              -(PowerSeries.C (c * q ^ i * (1 - a * q ^ j) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1)))) *
                PowerSeries.X * F2) := by
            calc _ = -(PowerSeries.C (c * q ^ i * (1 - a * q ^ j) / ((1 - c * q ^ i) * (1 - c * q ^ (i + 1)))) *
                PowerSeries.X * F2) * (F1⁻¹ * F1) := by ring
              _ = _ := by rw [hF1', mul_one]
          rw [h1]
          linear_combination hsh
        calc (1 - PowerSeries.C ((a * q ^ j - 1) * c * q ^ i / (d i * d (i + 1))) *
                PowerSeries.X * (F2 * F1⁻¹)) * (F1 * F0⁻¹)
            = ((1 - PowerSeries.C ((a * q ^ j - 1) * c * q ^ i / (d i * d (i + 1))) *
                PowerSeries.X * (F2 * F1⁻¹)) * F1) * F0⁻¹ := by ring
          _ = F0 * F0⁻¹ := by rw [hmul]
          _ = 1 := hF0
  have hT_zero : T 0 = common := by
    simp [T, common]
  have hS_zero : S 0 = common := by
    simp [S, common]
  exact ⟨by rw [← hT_zero]; exact trunc_coeff_eq level archT T hT0 hTrec depth 0 n hnd,
         by rw [← hS_zero]; exact trunc_coeff_eq (fun _ => 0) archS S hS0 hSrec depth 0 n hnd⟩

theorem wishpool_solution : wishpool_target_prop :=
  ⟨signed_shifts_proof, part2_proof⟩

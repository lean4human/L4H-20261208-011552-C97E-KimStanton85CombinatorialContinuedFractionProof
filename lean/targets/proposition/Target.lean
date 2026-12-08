import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse

open scoped BigOperators

/-- The exponents of the independent weights A, C and q. -/
abbrev KimStantonMonomial := Fin 3 → ℕ

/-- A labelled class whose objects have a monomial and a sign. -/
structure KimStantonSignedClass where
  Object : Type
  exponents : Object → KimStantonMonomial
  negative : Object → Bool

def kimStantonQ (k : ℕ) : KimStantonMonomial := ![0, 0, k]
def kimStantonA (k : ℕ) : KimStantonMonomial := ![1, 0, k]
def kimStantonC (k : ℕ) : KimStantonMonomial := ![0, 1, k]

def kimStantonPart (w : KimStantonMonomial) : KimStantonSignedClass :=
  ⟨ℕ, fun copies i => copies * w i, fun _ => false⟩

def kimStantonMarker (w : KimStantonMonomial) : KimStantonSignedClass :=
  ⟨Bool, fun marked => if marked then w else 0, id⟩

def kimStantonSingleton (w : KimStantonMonomial) : KimStantonSignedClass :=
  ⟨Unit, fun _ => w, fun _ => false⟩

def kimStantonMultiply (X Y : KimStantonSignedClass) : KimStantonSignedClass :=
  ⟨X.Object × Y.Object,
    fun p => X.exponents p.1 + Y.exponents p.2,
    fun p => xor (X.negative p.1) (Y.negative p.2)⟩

def kimStantonAdd (X Y : KimStantonSignedClass) : KimStantonSignedClass :=
  ⟨X.Object ⊕ Y.Object, Sum.elim X.exponents Y.exponents, Sum.elim X.negative Y.negative⟩

def kimStantonNegate (X : KimStantonSignedClass) : KimStantonSignedClass :=
  ⟨X.Object, X.exponents, fun o => !(X.negative o)⟩

/-- Labelled partitions in the coefficient of z^n of F(A*q^aShift,C*q^cShift).
The first two coordinates store multiplicities and the third stores optional markers. -/
def kimStantonPartitions (n aShift cShift : ℕ) : KimStantonSignedClass :=
  ⟨(Fin n → ℕ) × (Fin n → ℕ) × (Fin n → Bool),
    fun o => ∑ j : Fin n,
      ((o.1 j • kimStantonQ (j.val + 1)) +
        (o.2.1 j • kimStantonC (j.val + cShift)) +
        (if o.2.2 j then kimStantonA (j.val + aShift) else 0)),
    fun o => (Finset.univ.filter (fun j : Fin n => o.2.2 j = true)).card % 2 == 1⟩

/-- An actual pairing on the signed difference of two labelled classes. -/
def kimStantonPairs (X Y : KimStantonSignedClass) : Prop :=
  let difference := kimStantonAdd X (kimStantonNegate Y)
  ∃ partner : difference.Object → difference.Object,
    Function.Involutive partner ∧
    ∀ o, difference.exponents (partner o) = difference.exponents o ∧
      difference.negative (partner o) = !(difference.negative o)

/-- He, §§3–4, equations (4)–(6), with z-degree n+1 on both sides.
The factors of z on the right account for the size change from n+1 to n. -/
def kimStantonSignedShifts (n : ℕ) : Prop :=
  let F := kimStantonPartitions
  let geomC := kimStantonPart (kimStantonC 0)
  let geomCq := kimStantonPart (kimStantonC 1)
  let markA := kimStantonMarker (kimStantonA 0)
  let markAq := kimStantonMarker (kimStantonA 1)
  let A := kimStantonSingleton (kimStantonA 0)
  let C := kimStantonSingleton (kimStantonC 0)
  let add := kimStantonAdd
  let mul := kimStantonMultiply
  let neg := kimStantonNegate
  let subtract := fun X Y => add X (neg Y)
  let geom := mul geomC geomCq
  let simultaneous := subtract (F (n + 1) 1 1) (F (n + 1) 0 0)
  kimStantonPairs simultaneous (mul (subtract A C) (mul geom (F n 1 2))) ∧
  kimStantonPairs simultaneous
    (subtract (mul A (mul geomC (F n 1 1))) (mul C (mul markAq (mul geom (F n 2 2))))) ∧
  kimStantonPairs (subtract (F (n + 1) 0 1) (F (n + 1) 0 0))
    (neg (mul C (mul markA (mul geom (F n 1 2)))))

abbrev KimStantonField := FractionRing (MvPolynomial (Fin 3) ℤ)

noncomputable def kimStantonVariable (i : Fin 3) : KimStantonField :=
  algebraMap (MvPolynomial (Fin 3) ℤ) KimStantonField (MvPolynomial.X i)

noncomputable def kimStantonSeries (A C q : KimStantonField) : PowerSeries KimStantonField :=
  let shifted := fun (u : KimStantonField) (n : ℕ) =>
    (Finset.range n).prod fun j => 1 - u * q ^ j
  PowerSeries.mk fun n => shifted A n / (shifted q n * shifted C n)

/-- A finite tail with terminal tail 1. At the root, depth n suffices through degree n. -/
noncomputable def kimStantonTruncation (level arch : ℕ → KimStantonField) :
    ℕ → ℕ → PowerSeries KimStantonField
  | 0, _ => 1
  | depth + 1, i =>
    (1 - PowerSeries.C (level i) * PowerSeries.X -
      PowerSeries.C (arch i) * PowerSeries.X * kimStantonTruncation level arch depth (i + 1))⁻¹

/-- Problem 8.5, using the signed combinatorial proof in He (2026), §§2–6.
The witnesses are the three weight-preserving sign-reversing matchings.
The coefficient checks link their common series to both fractions in Theorem 5.12. -/
noncomputable def wishpool_target_prop : Prop :=
  let a := kimStantonVariable 0
  let c := kimStantonVariable 1
  let q := kimStantonVariable 2
  let d := fun i : ℕ => 1 - c * q ^ i
  let level := fun i : ℕ => a * q ^ i / d i
  -- The arch indexed by i has its down step from height i+1.
  let archT := fun i : ℕ => (a * q ^ (i + 1) - 1) * c * q ^ i / (d i * d (i + 1))
  let archS := fun i : ℕ =>
    if i % 2 = 0 then
      (a - c * q ^ (i / 2)) * q ^ (i / 2) / (d i * d (i + 1))
    else
      (a * q ^ ((i + 1) / 2) - 1) * c * q ^ i / (d i * d (i + 1))
  let common := kimStantonSeries (a * q) (c * q) q * (kimStantonSeries a c q)⁻¹
  (∀ n, kimStantonSignedShifts n) ∧
  ∀ n depth : ℕ, n ≤ depth →
    PowerSeries.coeff n (kimStantonTruncation level archT depth 0) = PowerSeries.coeff n common ∧
    PowerSeries.coeff n (kimStantonTruncation (fun _ => 0) archS depth 0) = PowerSeries.coeff n common

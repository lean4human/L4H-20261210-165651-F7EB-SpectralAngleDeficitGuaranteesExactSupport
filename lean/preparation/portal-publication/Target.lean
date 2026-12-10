import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-- The spanning directed cycle on zero-based vertices. -/
def SpectralAngleDeficits.cycleArc {n : ℕ} (src dst : Fin (n + 1)) : Prop :=
  src.val + 1 = dst.val ∨ (dst = 0 ∧ src = Fin.last n)

/-- An arc of the graph obtained by adding the prescribed extra edges. -/
def SpectralAngleDeficits.arc {n : ℕ} (extra : Finset (Fin (n + 1) × Fin (n + 1)))
    (src dst : Fin (n + 1)) : Prop :=
  SpectralAngleDeficits.cycleArc src dst ∨ (src, dst) ∈ extra

/-- The deficit of the cycle formed by an extra edge and the path back along the spanning cycle. -/
def SpectralAngleDeficits.deficit {n : ℕ} (edge : Fin (n + 1) × Fin (n + 1)) : ℕ :=
  n - ((edge.1.val + (n + 1) - edge.2.val) % (n + 1))

/-- The gcd of the deficits divides the order if and only if every common divisor does. -/
def SpectralAngleDeficits.gcdCondition (n : ℕ)
    (extra : Finset (Fin (n + 1) × Fin (n + 1))) : Prop :=
  ∀ d : ℕ, (∀ edge ∈ extra, d ∣ SpectralAngleDeficits.deficit edge) → d ∣ n + 1

/-- The paper's threshold for the number of distinct deficits. -/
def SpectralAngleDeficits.countCondition (n : ℕ)
    (extra : Finset (Fin (n + 1) × Fin (n + 1))) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ¬ (q ∣ n + 1) ∧ (∀ k : ℕ, 0 < k → k < q → k ∣ n + 1) ∧
    n / q < (extra.image SpectralAngleDeficits.deficit).card

/-- Each upper-half-plane spectral angle can be realised with all prescribed weights nonzero. -/
def SpectralAngleDeficits.fullExactAngles {n : ℕ}
    (extra : Finset (Fin (n + 1) × Fin (n + 1))) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < Real.pi →
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ dst src, A dst src ≠ 0 ↔ SpectralAngleDeficits.arc extra src dst) ∧
      Complex.exp ((θ : ℂ) * Complex.I) ∈ spectrum ℂ (A.map (fun x => (x : ℂ)))

/-- A condition guarantees full exact-support angular realisability for all the paper's graphs. -/
def SpectralAngleDeficits.guaranteesFullExactAngles
    (condition : (n : ℕ) → Finset (Fin (n + 1) × Fin (n + 1)) → Prop) : Prop :=
  ∀ (n : ℕ) (extra : Finset (Fin (n + 1) × Fin (n + 1))),
    0 < n → extra.Nonempty →
    (∀ edge ∈ extra, ¬ SpectralAngleDeficits.cycleArc edge.1 edge.2) →
    condition n extra → SpectralAngleDeficits.fullExactAngles extra

/-- Does either deficit-based guarantee of §5.2 extend to exact support as asked in §6? -/
def wishpool_target_prop : Prop :=
  SpectralAngleDeficits.guaranteesFullExactAngles SpectralAngleDeficits.gcdCondition ∨
    SpectralAngleDeficits.guaranteesFullExactAngles SpectralAngleDeficits.countCondition

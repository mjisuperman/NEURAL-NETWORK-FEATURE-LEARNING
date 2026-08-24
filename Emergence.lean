import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Topology.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.Ring.Abs

namespace EmergenceProof

open Real Filter
open scoped Topology


-- ============================================================
-- Section 2.1 — Model and Assumptions (A1)-(A6)
-- ============================================================

-- §2.1 (A5): activation structure sigma = sum c_k He_k, c_0 = 0, c_1 != 0
structure Activation where
  /-- Hermite coefficient `c_k` (probabilist convention). -/
  coeff : ℕ → ℝ
  /-- `c₀ = 0`。 -/
  coeff0 : coeff 0 = 0
  /-- `c₁ ≠ 0` (else the activation degenerates to a constant). -/
  coeff1_ne : coeff 1 ≠ 0
  /-- Analytic and bounded on the strip `{|Im z| < log R}` (Cauchy coefficient bound): there is `R > 1` and `C > 0`
      with `|c_k| ≤ C·R^{-k}` for every `k` (geometric decay). -/
  analytic : ∃ (R C : ℝ), 1 < R ∧ 0 < C ∧
    (∀ k : ℕ, abs (coeff k) ≤ C * rpow R (-↑k))
  /-- Non-polynomial: non-zero coefficients persist at every order. -/
  nonPoly : ∀ d : ℕ, ∃ k, d < k ∧ coeff k ≠ 0

-- §2.1: nonemptiness witness
theorem activation_nonempty : Nonempty Activation := by
  have h2 : (0:ℝ) < 2 := by norm_num
  refine ⟨{ coeff := fun k => if k = 0 then 0 else ((2:ℝ) ^ k)⁻¹
          , coeff0 := by simp
          , coeff1_ne := by norm_num
          , analytic := ⟨2, 1, by norm_num, one_pos, fun k => ?_⟩
          , nonPoly := fun d => ⟨d + 1, Nat.lt_succ_self d, by simp⟩ }⟩
  have hneg : rpow 2 (-(k:ℝ)) = (rpow 2 (k:ℝ))⁻¹ := Real.rpow_neg (le_of_lt h2) _
  have hnat : rpow 2 (k:ℝ) = (2:ℝ) ^ k := Real.rpow_natCast 2 k
  rw [one_mul, hneg, hnat]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, if_false]
    exact le_of_eq (abs_of_pos (by positivity))

-- §5 Def. 1: double factorial (2k-1)!! (defined early; used by Thm 3 / Def. 1)
def df1 (k : ℕ) : ℕ := (2 * k - 1).doubleFactorial

-- §5 Def. 1: positivity of (2k-1)!!
theorem df1_pos (k : ℕ) : 0 < df1 k := by
  simp only [df1]
  exact Nat.doubleFactorial_pos _

-- §2.1 (A6): critical exponent alpha_l = (l-1)/(2l)
noncomputable def alphaCrit (ℓ : ℕ) : ℝ := (↑ℓ - 1) / (2 * ↑ℓ)

-- §2.1 (A6): alpha_l < 1/2 for all l
theorem alphaCrit_lt_half (ℓ : ℕ) (hℓ : ℓ ≠ 0) : alphaCrit ℓ < 1 / 2 := by
  rw [alphaCrit]
  have h2ℓ : 0 < (2 : ℝ) * ↑ℓ := by positivity
  field_simp [h2ℓ]
  linarith

-- §4 eq. (20): exponent identity (l+1)·alpha_l - l/2 = -1/(2l)
theorem scaleExponentIdentity (ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    (↑ℓ + 1) * alphaCrit ℓ + (-(↑ℓ : ℝ) / 2) = -1 / (2 * ↑ℓ) := by
  rw [alphaCrit]
  field_simp
  ring

-- ============================================================
-- Section 2.2 — One-Step Gradient and the Perturbation
-- ============================================================

-- §2.2 (A6): learning rate eta = c·n^alpha
noncomputable def etaParam (c n α : ℝ) : ℝ := c * n ^ α

-- §2.2 eq. (4): effective perturbation epsilon = eta/sqrt(N)
noncomputable def epsEff (c γ n α : ℝ) : ℝ := c / sqrt γ * rpow n (α - 1 / 2)

-- §2.2 eq. (5): amplitude epsilon_0 = c/sqrt(gamma)
noncomputable def eps0 (c γ : ℝ) : ℝ := c / sqrt γ

-- §2.2 eq. (5): critical scaling epsilon = epsilon_0·n^{-1/(2l)}
theorem epsCrit_identity (c γ n : ℝ) (ℓ : ℕ) (hℓ : ℓ ≠ 0) :
    epsEff c γ n (alphaCrit ℓ) = eps0 c γ * rpow n (-1 / (2 * ↑ℓ)) := by
  rw [epsEff, eps0]
  have hExp : alphaCrit ℓ - 1 / 2 = -1 / (2 * ↑ℓ) := by
    rw [alphaCrit]
    field_simp
    ring
  rw [hExp]

-- ============================================================
-- Section 2.4 — Rank–Fluctuation Decomposition (Proposition 1)
-- ============================================================

-- §2.4 Prop. 1: rank-one dominance of the fluctuation term
structure RankOneDominance (Trk1 Tfl : ℕ → ℝ) where
  /-- For every `k > ℓ` there is a universal constant with `‖Tfl‖ ≤ C·n^{-1/2}·‖Trk1‖`. -/
  holds : ∀ (k ℓ : ℕ), ℓ < k →
    ∃ (C : ℝ), 0 < C ∧
      ∀ (n : ℕ), Tfl n ≤ C * rpow (↑n) (-1 / 2) * Trk1 n

-- §2.4: nonemptiness witness
theorem rankOneDominance_nonempty :
    Nonempty (RankOneDominance (fun _ => 1) (fun _ => 0)) :=
  ⟨{ holds := fun _ _ _ => ⟨1, one_pos, fun n => by
      have h : (0:ℝ) ≤ rpow (↑n) (-1 / 2) := rpow_nonneg (Nat.cast_nonneg n) _
      exact mul_nonneg (mul_nonneg zero_le_one h) zero_le_one⟩ }⟩

-- ============================================================
-- Section 3 — Theorem 2: Chevet's Two-Sided Operator-Norm Bound
-- ============================================================

-- §3 Thm. 2: Chevet two-sided bound c·typ <= op <= C·typ
structure ChevetTwoSided (op typ : ℕ → ℝ) where
  /-- Universal lower-bound constant. -/
  c₀ : ℝ
  /-- Universal upper-bound constant. -/
  C₀ : ℝ
  /-- `0 < c₀`。 -/
  hc₀ : 0 < c₀
  /-- `c₀ ≤ C₀`。 -/
  hc₀C₀ : c₀ ≤ C₀
  /-- Two-sided bound: `c₀·typ n ≤ op n ≤ C₀·typ n` for all sufficiently large `n`. -/
  holds : ∀ n, c₀ * typ n ≤ op n ∧ op n ≤ C₀ * typ n

-- §3: nonemptiness witness
theorem chevetTwoSided_nonempty (typ : ℕ → ℝ) : Nonempty (ChevetTwoSided typ typ) :=
  ⟨{ c₀ := 1, C₀ := 1, hc₀ := one_pos, hc₀C₀ := le_refl 1
   , holds := fun _ => ⟨by simp, by simp⟩ }⟩

-- §3 Lem. 1/2: row-norm lower bound
structure RowNormLowerBound (op : ℕ → ℝ) (typ : ℕ → ℝ) where
  /-- Witness constant for the lower bound `op n ≥ (1-o(1))·typ n`. -/
  c₁ : ℝ
  hc₁ : 0 < c₁
  holds : ∀ n, op n ≥ c₁ * typ n

-- §3: nonemptiness witness
theorem rowNormLowerBound_nonempty (typ : ℕ → ℝ) : Nonempty (RowNormLowerBound typ typ) :=
  ⟨{ c₁ := 1, hc₁ := one_pos, holds := fun _ => by simp }⟩

-- ============================================================
-- Section 4 — Theorem 3: Elementary Taylor-Remainder Bound
-- ============================================================

-- §4 eq. (20): scaling identity eta^{l+1}·N^{-l/2} = c^{l+1}·gamma^{-l/2}·n^{-1/(2l)}
theorem scalingIdentity (c γ n : ℝ) (ℓ : ℕ) (hc : 0 < c) (hγ : 0 < γ) (hn : 0 < n)
    (hℓ : ℓ ≠ 0) :
    etaParam c n (alphaCrit ℓ) ^ ((↑ℓ : ℝ) + 1) * (γ * n) ^ (-(↑ℓ : ℝ) / 2)
    = c ^ ((↑ℓ : ℝ) + 1) * γ ^ (-(↑ℓ : ℝ) / 2) * n ^ (-1 / (2 * (↑ℓ : ℝ))) := by
  rw [etaParam]
  -- η = c·n^α expands as c * n^α, hence (c·n^α)^{ℓ+1} = c^{ℓ+1}·(n^α)^{ℓ+1}
  rw [Real.mul_rpow (le_of_lt hc) (rpow_nonneg (le_of_lt hn) (alphaCrit ℓ))]
  -- (n^α)^{ℓ+1} = n^{α(ℓ+1)}
  rw [← rpow_mul (le_of_lt hn)]
  -- (γ·n)^{-ℓ/2} = γ^{-ℓ/2}·n^{-ℓ/2}
  rw [Real.mul_rpow (le_of_lt hγ) (le_of_lt hn)]
  -- swap γ^{-ℓ/2} with n^{-ℓ/2} so the two n-powers are adjacent
  rw [mul_comm (γ ^ (-(↑ℓ : ℝ) / 2)) (n ^ (-(↑ℓ : ℝ) / 2))]
  -- pull the second n-power out so (n^α)^{ℓ+1} and n^{-ℓ/2} are adjacent
  rw [← mul_assoc (c ^ ((↑ℓ : ℝ) + 1) * n ^ (alphaCrit ℓ * ((↑ℓ : ℝ) + 1))) (n ^ (-(↑ℓ : ℝ) / 2)) (γ ^ (-(↑ℓ : ℝ) / 2))]
  rw [mul_assoc (c ^ ((↑ℓ : ℝ) + 1)) (n ^ (alphaCrit ℓ * ((↑ℓ : ℝ) + 1))) (n ^ (-(↑ℓ : ℝ) / 2))]
  -- combine the two n-powers: n^{α(ℓ+1)}·n^{-ℓ/2} = n^{α(ℓ+1) - ℓ/2}
  rw [← rpow_add hn]
  -- exponent core: (↑ℓ+1)·α_ℓ - ℓ/2 = -1/(2ℓ)
  rw [mul_comm (alphaCrit ℓ) ((↑ℓ : ℝ) + 1)]
  rw [scaleExponentIdentity ℓ hℓ]
  ring

-- §4 Thm. 3: Taylor-remainder operator-norm bound
structure TaylorRemainderBound (rem : ℕ → ℕ → ℝ) (thr : ℕ → ℝ) where
  /-- Constant `A > 0` independent of `n, ℓ`. -/
  A : ℝ
  hA : 0 < A
  /-- Upper bound (admissible region only): `ℓ ≠ 0` and `↑ℓ ≤ ℓ*(n)` ⟹ `rem ℓ n ≤ A·n^{-1/(2ℓ)}·(2ℓ+1)‼`. -/
  holds (ℓ n : ℕ) (hℓ : ℓ ≠ 0) (hreg : (↑ℓ : ℝ) ≤ thr n) :
    rem ℓ n ≤ A * rpow (↑n) (-1 / (2 * ↑ℓ)) * ↑(df1 (ℓ + 1))

-- ============================================================
-- Section 5 — The Threshold Equation and Matched Bounds
-- ============================================================

-- §5 Def. 1: growth coefficient beta_k = |c_k|·(2k-1)!!·epsilon_0^k
noncomputable def betaK (act : Activation) (ε₀ : ℝ) (k : ℕ) : ℝ :=
  abs (act.coeff k) * ↑(df1 k) * rpow ε₀ (↑k)

-- §5 Def. 1: growth function phi(k) = log(beta_k)
noncomputable def growthFunc (act : Activation) (ε₀ : ℝ) (k : ℕ) : ℝ :=
  log (betaK act ε₀ k)

-- §5 Thm. 5: threshold equation l·phi(l) = (1/2)·log n
def thresholdEq (act : Activation) (ε₀ : ℝ) (ℓ : ℕ) (n : ℝ) : Prop :=
  (↑ℓ : ℝ) * growthFunc act ε₀ ℓ = (1 / 2) * log n

-- §5 Thm. 5: asymptotic uniqueness of the threshold
theorem threshold_unique {act : Activation} {ε₀ : ℝ} (g : ℕ → ℝ)
    (hg : ∀ ℓ : ℕ, g ℓ = (↑ℓ : ℝ) * growthFunc act ε₀ ℓ)
    (hmono : StrictMono g) (ℓ₁ ℓ₂ n : ℕ)
    (h1 : thresholdEq act ε₀ ℓ₁ n) (h2 : thresholdEq act ε₀ ℓ₂ n) :
    ℓ₁ = ℓ₂ := by
  rw [thresholdEq] at h1 h2
  have heq : g ℓ₁ = g ℓ₂ := by rw [hg ℓ₁, hg ℓ₂, h1, h2]
  exact hmono.injective heq

-- §5 Cor. 2: Hille refinement, l*(n) ~ sqrt(log n / log log n)
structure HilleBound (act : Activation) (ε₀ : ℝ) where
  /-- Existence (Hille gives `φ(k) → ∞`): the threshold equation has a positive solution for every `n`. -/
  thresholdExists (n : ℝ) : ∃ ℓ : ℕ, 0 < ℓ ∧ thresholdEq act ε₀ ℓ n
  /-- Leading order of the threshold: `ℓ*(n) / √(log n / log log n) → 1`. -/
  thresholdLimit :
    Tendsto (fun n : ℝ => (↑(Classical.choose (thresholdExists n)) : ℝ) / sqrt (log n / log (log n)))
      (Filter.atTop : Filter ℝ) (𝓝 1)

-- §5 Thm. 6: matched lower bound (sharpness)
structure MatchingLowerBound (rem : ℕ → ℕ → ℝ) (thr : ℕ → ℝ) where
  /-- Relative slack `δ` above the threshold (symbolic; no explicit value). -/
  δ : ℝ
  hδ : 0 < δ
  /-- Lower bound (failure region only): `(1+δ)·ℓ*(n) ≤ ↑ℓ` ⟹ `1 < rem ℓ n`, i.e. the remainder is not controlled by `O(1)`. -/
  divergesAbove : ∀ (ℓ n : ℕ), (1 + δ) * thr n ≤ (↑ℓ : ℝ) → 1 < rem ℓ n

-- §5 Prop. 2: polynomial counterexample (no threshold)
theorem polyCounterExample {act : Activation} {d : ℕ} (ε₀ : ℝ)
    (hzero : ∀ k > d, act.coeff k = 0) (ℓ : ℕ) (hℓ : d < ℓ) (n : ℝ) (hn : 1 < n) :
    ¬ thresholdEq act ε₀ ℓ n := by
  intro hth
  rw [thresholdEq, growthFunc, betaK] at hth
  have hcoeff : act.coeff ℓ = 0 := hzero ℓ hℓ
  rw [hcoeff, abs_zero, zero_mul, zero_mul, log_zero] at hth
  have hlogpos : 0 < (1 / 2 : ℝ) * log n := mul_pos (by norm_num) (log_pos hn)
  linarith [hlogpos, hth]

-- §5 Thm. 7: phase diagram collapses to two intervals
structure PhaseDiagram (rem : ℕ → ℕ → ℝ) (thr : ℕ → ℝ) (Trk1 Tfl : ℕ → ℝ) where
  /-- Admissible region: rank-one dominance. -/
  below : RankOneDominance Trk1 Tfl
  /-- Admissible region: remainder controlled (`↑ℓ ≤ thr n`). -/
  remainder : TaylorRemainderBound rem thr
  /-- Failure region: remainder diverges (`(1+δ)·thr n ≤ ↑ℓ`). -/
  above : MatchingLowerBound rem thr

-- §5: nonemptiness witness
theorem phaseDiagram_nonempty :
    Nonempty (PhaseDiagram (fun ℓ _ => if (↑ℓ : ℝ) ≤ 1 then 0 else 2) (fun _ => 1)
      (fun _ => 1) (fun _ => 0)) := by
  refine ⟨{ below := Classical.choice rankOneDominance_nonempty
          , remainder := { A := 1, hA := one_pos, holds := ?_ }
          , above := { δ := 1, hδ := one_pos, divergesAbove := ?_ } }⟩
  · intro ℓ n _ hreg
    have h : (0:ℝ) ≤ rpow (↑n) (-1 / (2 * ↑ℓ)) := rpow_nonneg (Nat.cast_nonneg n) _
    have hd : (0:ℝ) ≤ (↑(df1 (ℓ + 1)) : ℝ) := Nat.cast_nonneg _
    simp only [if_pos hreg]
    exact mul_nonneg (mul_nonneg zero_le_one h) hd
  · intro ℓ _ hreg
    have hℓ : ¬ ((↑ℓ : ℝ) ≤ 1) := by
      intro h
      have : (2:ℝ) ≤ 1 := le_trans (by linarith [hreg]) h
      linarith
    simp only [if_neg hℓ]
    norm_num

-- §5 Lem. 3: non-concentration
structure NonConcentration (u : ℝ → ℝ) where
  /-- Witness that the ratio `max / sum → 0`. -/
  tendsToZero : Tendsto (fun n : ℝ => u n) (Filter.atTop : Filter ℝ) (𝓝 0)

-- §5: nonemptiness witness
theorem nonConcentration_nonempty : Nonempty (NonConcentration (fun _ => 0)) :=
  ⟨{ tendsToZero := tendsto_const_nhds }⟩

-- ============================================================
-- Section 6 — Isotropic Local Law and the Edge-Vanishing Exponent
-- ============================================================

-- §6 Thm. 8: isotropic local law
structure IsotropicLocalLaw (G : ℕ → ℝ → ℝ) (m : ℝ → ℝ) (err : ℕ → ℝ) where
  /-- Uniform deviation bound: `|⟨u,(zI - MMᵀ)⁻¹u⟩ - m_μ(z)| ≤ err n`. -/
  bound : ∀ (n : ℕ) (z : ℝ), abs (G n z - m z) ≤ err n
  /-- Vanishing error: `err n → 0`. -/
  vanish : Tendsto err (Filter.atTop : Filter ℕ) (𝓝 0)

-- §6: nonemptiness witness
theorem isotropicLocalLaw_nonempty (m : ℝ → ℝ) :
    Nonempty (IsotropicLocalLaw (fun _ z => m z) m (fun _ => 0)) :=
  ⟨{ bound := fun _ _ => by simp, vanish := tendsto_const_nhds }⟩

-- §6 Prop. 4: generic soft edge, kappa = 1/2 (sole external input (R))
structure SoftEdge where
  /-- Edge exponent `κ = 1/2` (generic; from the SCE saddle-point expansion). -/
  kappa : ℝ
  hkappa : kappa = 1 / 2
  /-- Witness constant `K > 0` (`√(b-x)·m₂(x) → K`). -/
  K : ℝ
  hK : 0 < K

-- §6: nonemptiness witness
theorem softEdge_nonempty : Nonempty SoftEdge :=
  ⟨{ kappa := 1 / 2, hkappa := rfl, K := 1, hK := one_pos }⟩

-- ============================================================
-- Section 7 — Universal Critical Exponent and the Jacobi Family
-- ============================================================

-- §7 Thm. 9: critical exponent beta = (1-kappa)/kappa (algebraic core)
theorem criticalExponentAlgebra {κ β : ℝ} (hκ : κ ≠ 0) (hβ : β = (1 - κ) / κ) :
    κ * (1 + β) = 1 := by
  rw [hβ]
  field_simp
  ring

-- §7 Thm. 9 (III): soft edge kappa = 1/2 yields beta = 1
theorem criticalExponentSoftEdge {κ β : ℝ} (hκ : κ = 1 / 2) (hβ : β = (1 - κ) / κ) :
    β = 1 := by
  rw [hβ, hκ]; norm_num

-- §7 Thm. 10 eq. (27): Jacobi parameter b_n = n + 2·1{n odd}
def jac (n : ℕ) : ℕ := n + 2 * (n % 2)

-- §7 Thm. 10: definitional form
theorem jac_eq (n : ℕ) : jac n = n + 2 * (n % 2) := rfl

-- §7 Thm. 10: two-step increment jac(n+2) = jac n + 2
theorem jac_add_two (n : ℕ) : jac (n + 2) = jac n + 2 := by
  unfold jac
  rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
  ring

-- §7 Thm. 10: n <= jac n
theorem le_jac (n : ℕ) : n ≤ jac n := by
  unfold jac
  have : 0 ≤ 2 * (n % 2) := Nat.zero_le (2 * (n % 2))
  linarith

-- §7 Thm. 10: positivity
theorem jac_pos {n : ℕ} (hn : 0 < n) : 0 < jac n := lt_of_lt_of_le hn (le_jac n)

-- §7 Thm. 10 / Lem. 4–Cor. 3: orthogonal residual polynomial family
structure OrthPolyStructure where
  /-- Jacobi-parameter sequence of the three-term recurrence for the monic orthogonal polynomials `{π_n}` of `ν`. -/
  b : ℕ → ℕ
  /-- Actual content of the external theorem: `b_n = n + 2·1{n odd}`. -/
  hb : ∀ n, b n = jac n

-- §7: nonemptiness witness
theorem orthPolyStructure_nonempty : Nonempty OrthPolyStructure :=
  ⟨{ b := jac, hb := fun _ => rfl }⟩

-- §7 Thm. 10: odd/even dichotomy b_n = n+2 (odd), b_n = n (even)
theorem thmC (ops : OrthPolyStructure) (n : ℕ) :
    (Odd n → ops.b n = n + 2) ∧ (Even n → ops.b n = n) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [ops.hb, jac, Nat.odd_iff.mp h]
  · simp [ops.hb, jac, Nat.even_iff.mp h]

-- §7 Cor. 4: normalisation kappa_tilde_l = |c_1|^l·|c_l|·||p_l||^2·gamma^{(1-l)/2}
noncomputable def kappaTildeOf (act : Activation) (ℓ : ℕ) (pnorm γ : ℝ) : ℝ :=
  rpow (abs (act.coeff 1)) (↑ℓ) * abs (act.coeff ℓ) * pnorm * rpow γ ((1 - ↑ℓ) / 2)

-- §7 Cor. 4: positivity
theorem kappaTildeOf_pos (act : Activation) (ℓ : ℕ) {pnorm γ : ℝ}
    (hcl : act.coeff ℓ ≠ 0) (hp : 0 < pnorm) (hγ : 0 < γ) :
    0 < kappaTildeOf act ℓ pnorm γ := by
  have h1 : 0 < abs (act.coeff 1) := abs_pos.mpr act.coeff1_ne
  have h2 : 0 < abs (act.coeff ℓ) := abs_pos.mpr hcl
  have h3 : 0 < rpow (abs (act.coeff 1)) (↑ℓ) := rpow_pos_of_pos h1 _
  have h4 : 0 < rpow γ ((1 - ↑ℓ) / 2) := rpow_pos_of_pos hγ _
  unfold kappaTildeOf
  exact mul_pos (mul_pos (mul_pos h3 h2) hp) h4

-- ============================================================
-- Section 8 — The BBP Bridge
-- ============================================================

-- §9.2 Step E4: critical coupling c_l* = (theta_bar / kappa_tilde_l)^{1/l}
noncomputable def critCoupling (thetaBar kappaTilde : ℝ) (ℓ : ℕ) : ℝ :=
  rpow (thetaBar / kappaTilde) (1 / ↑ℓ)

-- §8: critical BBP phase transition (external, Benaych-Georges–Nadakuditi 2011)
structure BBPPhaseTransition (theta : ℝ → ℝ) (A : ℝ → ℕ → ℝ) (thetaBar : ℝ) where
  /-- Critical spike strength is positive: `0 < θ̄` (Benaych-Georges–Nadakuditi 2011). -/
  hThetaBar : 0 < thetaBar
  /-- Subcritical: `θ(c) < θ̄` ⟹ `A_n(c) → 0` (`n → ∞`). -/
  below : ∀ c, theta c < thetaBar → Tendsto (A c) (Filter.atTop : Filter ℕ) (𝓝 0)
  /-- Supercritical: `θ(c) > θ̄` ⟹ `A_n(c) → A^∞(c) > 0`, and linear (`β = 1`). -/
  above : ∀ c, thetaBar < theta c →
    ∃ (Ainf : ℝ), 0 < Ainf ∧ Tendsto (A c) (Filter.atTop : Filter ℕ) (𝓝 Ainf)

-- §8: nonemptiness witness
theorem bbpPhaseTransition_nonempty (theta : ℝ → ℝ) {thetaBar : ℝ} (hTB : 0 < thetaBar) :
    Nonempty (BBPPhaseTransition theta (fun c _ => max 0 (theta c - thetaBar)) thetaBar) := by
  refine ⟨{ hThetaBar := hTB, below := ?_, above := ?_ }⟩
  · intro c hc
    have h0 : max 0 (theta c - thetaBar) = 0 := max_eq_left (by linarith)
    show Tendsto (fun _ : ℕ => max 0 (theta c - thetaBar)) (Filter.atTop : Filter ℕ) (𝓝 0)
    rw [h0]
    exact tendsto_const_nhds
  · intro c hc
    have hpos : 0 < theta c - thetaBar := by linarith
    have h0 : max 0 (theta c - thetaBar) = theta c - thetaBar := max_eq_right (le_of_lt hpos)
    refine ⟨theta c - thetaBar, hpos, ?_⟩
    show Tendsto (fun _ : ℕ => max 0 (theta c - thetaBar)) (Filter.atTop : Filter ℕ)
      (𝓝 (theta c - thetaBar))
    rw [h0]
    exact tendsto_const_nhds

-- §8: model spike strength theta_l(c) = theta_bar·(c/c_l*)^l
noncomputable def spikeStrength (thetaBar kappaTilde : ℝ) (ℓ : ℕ) (c : ℝ) : ℝ :=
  thetaBar * rpow (c / critCoupling thetaBar kappaTilde ℓ) (↑ℓ)

-- §8: subcritical crossing c < c_l* iff theta_l(c) < theta_bar
theorem spikeStrength_cross {thetaBar kappaTilde : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hTB : 0 < thetaBar) (hKT : 0 < kappaTilde) {c : ℝ} (hc : 0 < c) :
    c < critCoupling thetaBar kappaTilde ℓ ↔
      spikeStrength thetaBar kappaTilde ℓ c < thetaBar := by
  have hcStar : 0 < critCoupling thetaBar kappaTilde ℓ := by
    unfold critCoupling
    exact rpow_pos_of_pos (div_pos hTB hKT) _
  have hℓ0 : ℓ ≠ 0 := by omega
  have hratio : (0:ℝ) ≤ c / critCoupling thetaBar kappaTilde ℓ :=
    le_of_lt (div_pos hc hcStar)
  have hpow : rpow (c / critCoupling thetaBar kappaTilde ℓ) (↑ℓ)
      = (c / critCoupling thetaBar kappaTilde ℓ) ^ ℓ :=
    Real.rpow_natCast _ ℓ
  have key : spikeStrength thetaBar kappaTilde ℓ c < thetaBar ↔
      (c / critCoupling thetaBar kappaTilde ℓ) ^ ℓ < 1 := by
    rw [spikeStrength, hpow]
    constructor
    · intro h
      have h1 : thetaBar * (c / critCoupling thetaBar kappaTilde ℓ) ^ ℓ < thetaBar * 1 := by
        rw [mul_one]; exact h
      exact lt_of_mul_lt_mul_left h1 (le_of_lt hTB)
    · intro h
      calc thetaBar * (c / critCoupling thetaBar kappaTilde ℓ) ^ ℓ
          < thetaBar * 1 := mul_lt_mul_of_pos_left h hTB
        _ = thetaBar := mul_one _
  rw [key, pow_lt_one_iff_of_nonneg hratio hℓ0, div_lt_one hcStar]

-- §8: supercritical crossing c_l* < c iff theta_bar < theta_l(c)
theorem spikeStrength_cross' {thetaBar kappaTilde : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hTB : 0 < thetaBar) (hKT : 0 < kappaTilde) {c : ℝ} (hc : 0 < c) :
    critCoupling thetaBar kappaTilde ℓ < c ↔
      thetaBar < spikeStrength thetaBar kappaTilde ℓ c := by
  have hcStar : 0 < critCoupling thetaBar kappaTilde ℓ := by
    unfold critCoupling
    exact rpow_pos_of_pos (div_pos hTB hKT) _
  have hℓ0 : ℓ ≠ 0 := by omega
  have hratio : (0:ℝ) ≤ c / critCoupling thetaBar kappaTilde ℓ :=
    le_of_lt (div_pos hc hcStar)
  have hpow : rpow (c / critCoupling thetaBar kappaTilde ℓ) (↑ℓ)
      = (c / critCoupling thetaBar kappaTilde ℓ) ^ ℓ :=
    Real.rpow_natCast _ ℓ
  have key : thetaBar < spikeStrength thetaBar kappaTilde ℓ c ↔
      1 < (c / critCoupling thetaBar kappaTilde ℓ) ^ ℓ := by
    rw [spikeStrength, hpow]
    constructor
    · intro h
      have h1 : thetaBar * 1 < thetaBar * (c / critCoupling thetaBar kappaTilde ℓ) ^ ℓ := by
        rw [mul_one]; exact h
      exact lt_of_mul_lt_mul_left h1 (le_of_lt hTB)
    · intro h
      calc thetaBar = thetaBar * 1 := (mul_one _).symm
        _ < thetaBar * (c / critCoupling thetaBar kappaTilde ℓ) ^ ℓ :=
            mul_lt_mul_of_pos_left h hTB
  rw [key, one_lt_pow_iff_of_nonneg hratio hℓ0, one_lt_div hcStar]

-- §8: subcritical side non-empty
theorem exists_subcritical {thetaBar kappaTilde : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hTB : 0 < thetaBar) (hKT : 0 < kappaTilde) :
    ∃ c : ℝ, 0 < c ∧ c < critCoupling thetaBar kappaTilde ℓ
      ∧ spikeStrength thetaBar kappaTilde ℓ c < thetaBar := by
  have hcStar : 0 < critCoupling thetaBar kappaTilde ℓ := by
    unfold critCoupling
    exact rpow_pos_of_pos (div_pos hTB hKT) _
  refine ⟨critCoupling thetaBar kappaTilde ℓ / 2, by linarith, by linarith, ?_⟩
  exact (spikeStrength_cross hℓ hTB hKT (by linarith)).mp (by linarith)

-- §8: supercritical side non-empty
theorem exists_supercritical {thetaBar kappaTilde : ℝ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hTB : 0 < thetaBar) (hKT : 0 < kappaTilde) :
    ∃ c : ℝ, 0 < c ∧ critCoupling thetaBar kappaTilde ℓ < c
      ∧ thetaBar < spikeStrength thetaBar kappaTilde ℓ c := by
  have hcStar : 0 < critCoupling thetaBar kappaTilde ℓ := by
    unfold critCoupling
    exact rpow_pos_of_pos (div_pos hTB hKT) _
  refine ⟨2 * critCoupling thetaBar kappaTilde ℓ, by linarith, by linarith, ?_⟩
  exact (spikeStrength_cross' hℓ hTB hKT (by linarith)).mp (by linarith)

-- §8 Lem. 5: peeling main term s_k = lambda_k·pi_k
structure PeelingResidual (s lam pi : ℕ → ℝ) where
  /-- Main-term relation: `s_k = λ_k · π_k` (`π_k` the product of the two orthogonal-residual norms). -/
  main : ∀ k, s k = lam k * pi k

-- §8: nonemptiness witness
theorem peelingResidual_nonempty (lam pi : ℕ → ℝ) :
    Nonempty (PeelingResidual (fun k => lam k * pi k) lam pi) :=
  ⟨{ main := fun _ => rfl }⟩

-- §8 Lem. 5: sequential peeling
structure SequentialPeeling (gap res : ℕ → ℝ) where
  /-- Separation: the spectral gap between the first `ℓ-1` supercritical modes and the bulk has a positive uniform lower bound `δ`. -/
  separated : ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ gap k
  /-- Vanishing remainder: `res n → 0`. -/
  vanish : Tendsto res (Filter.atTop : Filter ℕ) (𝓝 0)

-- §8: nonemptiness witness
theorem sequentialPeeling_nonempty :
    Nonempty (SequentialPeeling (fun _ => 1) (fun _ => 0)) :=
  ⟨{ separated := ⟨1, one_pos, fun _ => le_refl 1⟩, vanish := tendsto_const_nhds }⟩

-- §8: Weyl + Davis–Kahan sin(theta) stability
structure WeylDavisKahan (pert sinTheta gap : ℕ → ℝ) where
  /-- Davis–Kahan：`sin Θ_n ≤ ‖E_n‖ / gap_n`。 -/
  dk : ∀ n, 0 < gap n → sinTheta n ≤ pert n / gap n
  /-- Vanishing perturbation: `‖E_n‖ → 0`, hence `sin Θ_n → 0`, leaving the critical behaviour unchanged. -/
  vanish : Tendsto pert (Filter.atTop : Filter ℕ) (𝓝 0)

-- §8: nonemptiness witness
theorem weylDavisKahan_nonempty (gap : ℕ → ℝ) :
    Nonempty (WeylDavisKahan (fun _ => 0) (fun _ => 0) gap) :=
  ⟨{ dk := fun _ _ => by simp, vanish := tendsto_const_nhds }⟩

-- ============================================================
-- Section 9.1 — The Order Parameter
-- ============================================================

-- §9.1 eq. (30): order parameter A_l = ||P_{U_l} q_l||^2 (identification interface)
structure OrderParamAlignment (orderParam A : ℝ → ℕ → ℝ) where
  /-- `∀ c n, A_ℓ,n(c) = A_n(c)`。 -/
  holds : ∀ c n, orderParam c n = A c n

-- §9.1: nonemptiness witness
theorem orderParamAlignment_nonempty (A : ℝ → ℕ → ℝ) : Nonempty (OrderParamAlignment A A) :=
  ⟨{ holds := fun _ _ => rfl }⟩

-- ============================================================
-- Section 9.2 — Complete Proof of Theorem 1
-- ============================================================

-- §9.2 Step E4: c_l* > 0
theorem thmE_crit {thetaBar kappaTilde : ℝ} (ℓ : ℕ)
    (hThetaBar : 0 < thetaBar) (hKappa : 0 < kappaTilde) :
    0 < critCoupling thetaBar kappaTilde ℓ := by
  unfold critCoupling
  exact rpow_pos_of_pos (div_pos hThetaBar hKappa) _

-- §2.5 / §9.2 Thm. 1: emergence phase transition (complete proof)
theorem thmE (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (thetaBar kappaTilde : ℝ) (hKT : 0 < kappaTilde)
    (A orderParam : ℝ → ℕ → ℝ)
    (hBBP : BBPPhaseTransition (spikeStrength thetaBar kappaTilde ℓ) A thetaBar)
    (hAlign : OrderParamAlignment orderParam A) :
    0 < critCoupling thetaBar kappaTilde ℓ
    ∧ (∀ c, 0 < c → c < critCoupling thetaBar kappaTilde ℓ →
        Tendsto (orderParam c) (Filter.atTop : Filter ℕ) (𝓝 0))
    ∧ (∀ c, 0 < c → critCoupling thetaBar kappaTilde ℓ < c →
        ∃ Ainf : ℝ, 0 < Ainf ∧ Tendsto (orderParam c) (Filter.atTop : Filter ℕ) (𝓝 Ainf)) := by
  -- θ̄ > 0 is read from the BBP interface's own fields (no extra hypothesis, to avoid duplicating the premise)
  have hTB : 0 < thetaBar := hBBP.hThetaBar
  refine ⟨thmE_crit ℓ hTB hKT, ?_, ?_⟩
  · -- Subcritical: c < c_ℓ* ⟹ (②, proved) θ_ℓ(c) < θ̄ ⟹ (③, BBP) A_n(c) → 0
    --          ⟹ (④, identification interface) order parameter → 0
    intro c hc_pos hc_lt
    have hθ : spikeStrength thetaBar kappaTilde ℓ c < thetaBar :=
      (spikeStrength_cross hℓ hTB hKT hc_pos).mp hc_lt
    have hfun : orderParam c = A c := funext fun n => hAlign.holds c n
    rw [hfun]
    exact hBBP.below c hθ
  · -- Supercritical: c_ℓ* < c ⟹ (②', proved) θ̄ < θ_ℓ(c) ⟹ (③, BBP) ∃ A_∞ > 0, A_n(c) → A_∞
    --          ⟹ (④, identification interface) order parameter → A_∞
    intro c hc_pos hc_gt
    have hθ : thetaBar < spikeStrength thetaBar kappaTilde ℓ c :=
      (spikeStrength_cross' hℓ hTB hKT hc_pos).mp hc_gt
    obtain ⟨Ainf, hAinf_pos, hAinf_lim⟩ := hBBP.above c hθ
    refine ⟨Ainf, hAinf_pos, ?_⟩
    have hfun : orderParam c = A c := funext fun n => hAlign.holds c n
    rw [hfun]
    exact hAinf_lim

-- §9.2 Thm. 1: existential form
theorem thmE_exists (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (thetaBar kappaTilde : ℝ) (hKT : 0 < kappaTilde)
    (A orderParam : ℝ → ℕ → ℝ)
    (hBBP : BBPPhaseTransition (spikeStrength thetaBar kappaTilde ℓ) A thetaBar)
    (hAlign : OrderParamAlignment orderParam A) :
    ∃ c_star : ℝ, 0 < c_star
      ∧ (∀ c, 0 < c → c < c_star → Tendsto (orderParam c) (Filter.atTop : Filter ℕ) (𝓝 0))
      ∧ (∀ c, 0 < c → c_star < c →
          ∃ Ainf : ℝ, 0 < Ainf ∧ Tendsto (orderParam c) (Filter.atTop : Filter ℕ) (𝓝 Ainf)) :=
  ⟨critCoupling thetaBar kappaTilde ℓ,
    thmE ℓ hℓ thetaBar kappaTilde hKT A orderParam hBBP hAlign⟩

-- §9.2 Thm. 1 (IV): explicit activation form with kappa_tilde_l
theorem thmE_explicit (act : Activation) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hcl : act.coeff ℓ ≠ 0)
    {pnorm γ thetaBar : ℝ} (hp : 0 < pnorm) (hγ : 0 < γ)
    (A orderParam : ℝ → ℕ → ℝ)
    (hBBP : BBPPhaseTransition (spikeStrength thetaBar (kappaTildeOf act ℓ pnorm γ) ℓ) A thetaBar)
    (hAlign : OrderParamAlignment orderParam A) :
    0 < critCoupling thetaBar (kappaTildeOf act ℓ pnorm γ) ℓ
    ∧ (∀ c, 0 < c → c < critCoupling thetaBar (kappaTildeOf act ℓ pnorm γ) ℓ →
        Tendsto (orderParam c) (Filter.atTop : Filter ℕ) (𝓝 0))
    ∧ (∀ c, 0 < c → critCoupling thetaBar (kappaTildeOf act ℓ pnorm γ) ℓ < c →
        ∃ Ainf : ℝ, 0 < Ainf ∧ Tendsto (orderParam c) (Filter.atTop : Filter ℕ) (𝓝 Ainf)) :=
  thmE ℓ hℓ thetaBar (kappaTildeOf act ℓ pnorm γ) (kappaTildeOf_pos act ℓ hcl hp hγ)
    A orderParam hBBP hAlign

-- §9.2: satisfiability of the hypotheses (both sides non-empty)
theorem thmE_hypotheses_satisfiable (ℓ : ℕ) (hℓ : 2 ≤ ℓ) {thetaBar kappaTilde : ℝ}
    (hTB : 0 < thetaBar) (hKT : 0 < kappaTilde) :
    ∃ A : ℝ → ℕ → ℝ,
      Nonempty (BBPPhaseTransition (spikeStrength thetaBar kappaTilde ℓ) A thetaBar)
      ∧ Nonempty (OrderParamAlignment A A)
      ∧ (∃ c : ℝ, 0 < c ∧ c < critCoupling thetaBar kappaTilde ℓ
            ∧ spikeStrength thetaBar kappaTilde ℓ c < thetaBar)
      ∧ (∃ c : ℝ, 0 < c ∧ critCoupling thetaBar kappaTilde ℓ < c
            ∧ thetaBar < spikeStrength thetaBar kappaTilde ℓ c) :=
  ⟨fun c _ => max 0 (spikeStrength thetaBar kappaTilde ℓ c - thetaBar),
    bbpPhaseTransition_nonempty (spikeStrength thetaBar kappaTilde ℓ) hTB,
    orderParamAlignment_nonempty _,
    exists_subcritical hℓ hTB hKT,
    exists_supercritical hℓ hTB hKT⟩

-- ============================================================
-- Section 2.1 — Assumption Bundles (A1)-(A6)
-- ============================================================

-- §2.1: external hypothesis bundle (A1)-(A6)
structure EmergenceAssumptionsCore
    (rem : ℕ → ℕ → ℝ) (thr Trk1 Tfl op typ : ℕ → ℝ)
    (G : ℕ → ℝ → ℝ) (m : ℝ → ℝ) (err : ℕ → ℝ)
    (s lam pi gap res pert sinTheta : ℕ → ℝ) (u : ℝ → ℝ) where
  /-- §3 Theorem 2: Chevet two-sided bound. -/
  chevet : ChevetTwoSided op typ
  /-- §3 Lemmas 1/2: row-norm lower bound. -/
  rowNorm : RowNormLowerBound op typ
  /-- §5 Theorem 7: phase diagram = rank-one dominance + remainder upper bound + matched lower bound. -/
  phase : PhaseDiagram rem thr Trk1 Tfl
  /-- §5 Lemma 3: non-concentration. -/
  nonConc : NonConcentration u
  /-- §6 Theorem 8: isotropic local law. -/
  isoLocal : IsotropicLocalLaw G m err
  /-- §6 Prop. 4 / A3: soft edge (R). -/
  edge : SoftEdge
  /-- §7 Theorem 10: Jacobi parameters of the orthogonal residual family. -/
  orth : OrthPolyStructure
  /-- §8 Lemma 5: sequential-peeling main term. -/
  peel : PeelingResidual s lam pi
  /-- §8 Lemma 5: sequential BGN peeling. -/
  seqPeel : SequentialPeeling gap res
  /-- §12 Weyl + Davis–Kahan。 -/
  wdk : WeylDavisKahan pert sinTheta gap

-- §2.1: joint satisfiability witness
theorem emergenceAssumptionsCore_nonempty :
    Nonempty (EmergenceAssumptionsCore
      (fun ℓ _ => if (↑ℓ : ℝ) ≤ 1 then 0 else 2) (fun _ => 1)
      (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1)
      (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0)
      (fun _ => 0) (fun _ => 0) (fun _ => 0)) :=
  ⟨{ chevet := Classical.choice (chevetTwoSided_nonempty (fun _ => 1))
   , rowNorm := Classical.choice (rowNormLowerBound_nonempty (fun _ => 1))
   , phase := Classical.choice phaseDiagram_nonempty
   , nonConc := Classical.choice nonConcentration_nonempty
   , isoLocal := Classical.choice (isotropicLocalLaw_nonempty (fun _ => 0))
   , edge := Classical.choice softEdge_nonempty
   , orth := Classical.choice orthPolyStructure_nonempty
   , peel := { main := fun _ => by norm_num }
   , seqPeel := Classical.choice sequentialPeeling_nonempty
   , wdk := Classical.choice (weylDavisKahan_nonempty (fun _ => 1)) }⟩

-- §2.1: full bundle, including the Hille bound (Cor. 2)
structure EmergenceAssumptions
    (rem : ℕ → ℕ → ℝ) (thr Trk1 Tfl op typ : ℕ → ℝ)
    (G : ℕ → ℝ → ℝ) (m : ℝ → ℝ) (err : ℕ → ℝ)
    (s lam pi gap res pert sinTheta : ℕ → ℝ) (u : ℝ → ℝ)
    (act : Activation) (ε₀ : ℝ) where
  /-- Core part (joint satisfiability proved). -/
  core : EmergenceAssumptionsCore rem thr Trk1 Tfl op typ G m err s lam pi gap res pert sinTheta u
  /-- §5 Corollary 2 (Hille threshold order) — the only interface without a witness. -/
  hille : HilleBound act ε₀

end EmergenceProof

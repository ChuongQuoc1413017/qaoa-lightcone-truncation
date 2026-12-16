/-
Early measurement and truncation of QAOA light cones: formal verification of the main theorems.

Theorem and equation numbers refer to the paper. The circuit is defined in `rho` and `cutProb` (density matrices, link weights, angles,
measurements). Main results: `support` (Lemma 1), `early_measurement` (Theorem 3), `arc_lemma` (Lemma 9, diagonal unitaries),
`markov_bound`, `deletion_bound`, `deletion_bound'` (Theorem 8), `markov_rule` (Theorem 14), `deletion_rule` (Theorem 15).
Checked with Lean 4.37.0 and Mathlib v4.37.0. The commands at the end list the axioms used by each result.
-/
module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section
open scoped Matrix.Norms.L2Operator
open Matrix Finset
noncomputable section
namespace QAOA
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.longLine false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- operators on the qubits `V`; the norm is the operator norm -/
abbrev Op (V : Type*) := Matrix (V → Bool) (V → Bool) ℂ

/-- flip the bit of `w` -/
def flip (w : V) (x : V → Bool) : V → Bool := Function.update x w (!x w)
/-- `+1` for bit 0, `-1` for bit 1 -/
def sg (b : Bool) : ℝ := if b then -1 else 1
/-- Pauli `X` on `w` -/
def Xo (w : V) : Op V := fun x y => if x = flip w y then 1 else 0
/-- Pauli `Z` on `w` -/
def Zo (w : V) : Op V := diagonal fun x => (sg (x w) : ℂ)
/-- `Z` measurement of all nodes of `T`, outcomes averaged -/
def deph (T : Finset V) (A : Op V) : Op V := fun x y => if ∀ w ∈ T, x w = y w then A x y else 0

@[simp] lemma flip_flip (w : V) (x : V → Bool) : flip w (flip w x) = x := by
  ext v; by_cases h : v = w <;> simp [flip, h]
@[simp] lemma flip_self (w : V) (x : V → Bool) : flip w x w = !x w := by simp [flip]
@[simp] lemma flip_ne {w v : V} (h : v ≠ w) (x : V → Bool) : flip w x v = x v := by simp [flip, h]
lemma flip_inj {w : V} {x y : V → Bool} : flip w x = flip w y ↔ x = y :=
  ⟨fun h => by simpa using congrArg (flip w) h, fun h => by rw [h]⟩
@[simp] lemma sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]
lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

@[simp] lemma Xo_mul (w : V) (A : Op V) (x y) : (Xo w * A) x y = A (flip w x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flip w x)]
  · simp [Xo]
  · intro z _ hz
    have : ¬ x = flip w z := fun h => hz (by rw [h, flip_flip])
    simp [Xo, this]
  · simp
@[simp] lemma mul_Xo (w : V) (A : Op V) (x y) : (A * Xo w) x y = A x (flip w y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flip w y)]
  · simp [Xo]
  · intro z _ hz; simp [Xo, hz]
  · simp
@[simp] lemma Zo_mul (w : V) (A : Op V) (x y) : (Zo w * A) x y = sg (x w) * A x y := by simp [Zo]
@[simp] lemma mul_Zo (w : V) (A : Op V) (x y) : (A * Zo w) x y = A x y * sg (y w) := by simp [Zo]

lemma Xo_star (w : V) : star (Xo w) = Xo w := by
  ext x y
  have : (y = flip w x) ↔ (x = flip w y) := by
    constructor <;> intro h <;> rw [h, flip_flip]
  simp [Xo, Matrix.star_apply, this]
lemma Zo_star (w : V) : star (Zo w) = Zo w := by
  simp [Zo, star_eq_conjTranspose, diagonal_conjTranspose]
lemma Xo_sq (w : V) : Xo w * Xo w = 1 := by
  ext x y; simp [Xo, Matrix.one_apply, flip_inj]
lemma Zo_sq (w : V) : Zo w * Zo w = 1 := by
  ext x y
  by_cases h : x = y
  · subst h; simp [Zo, ← Complex.ofReal_mul, sg_sq]
  · simp [Zo, h]

lemma norm_le_one_of_star_mul (U : Op V) (h : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h1 : ‖U‖ * ‖U‖ = ‖(1 : Op V)‖ := by rw [← CStarRing.norm_star_mul_self, h]
  have h2 : ‖(1 : Op V)‖ ≤ 1 := by
    have := CStarRing.norm_star_mul_self (x := (1 : Op V))
    simp only [star_one, mul_one] at this
    nlinarith [norm_nonneg (1 : Op V)]
  nlinarith [norm_nonneg U]
lemma norm_Xo (w : V) : ‖Xo w‖ ≤ 1 := norm_le_one_of_star_mul _ (by rw [Xo_star, Xo_sq])
lemma norm_Zo (w : V) : ‖Zo w‖ ≤ 1 := norm_le_one_of_star_mul _ (by rw [Zo_star, Zo_sq])
lemma norm_conj_le {U W : Op V} (hU : ‖U‖ ≤ 1) (hW : ‖W‖ ≤ 1) (A : Op V) : ‖U * A * W‖ ≤ ‖A‖ := by
  calc ‖U * A * W‖ ≤ ‖U‖ * ‖A‖ * ‖W‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * ‖A‖ * 1 := by gcongr
    _ = ‖A‖ := by ring

/-- `X A X`, `Z A Z` -/
def cX (w : V) (A : Op V) : Op V := fun x y => A (flip w x) (flip w y)
def cZ (w : V) (A : Op V) : Op V := fun x y => sg (x w) * sg (y w) * A x y
lemma cX_eq (w : V) (A : Op V) : cX w A = Xo w * A * Xo w := by ext x y; simp [cX]
lemma cZ_eq (w : V) (A : Op V) : cZ w A = Zo w * A * Zo w := by ext x y; simp [cZ]; ring
lemma norm_cX (w : V) (A : Op V) : ‖cX w A‖ ≤ ‖A‖ := by rw [cX_eq]; exact norm_conj_le (norm_Xo w) (norm_Xo w) A
lemma norm_cZ (w : V) (A : Op V) : ‖cZ w A‖ ≤ ‖A‖ := by rw [cZ_eq]; exact norm_conj_le (norm_Zo w) (norm_Zo w) A
lemma norm_mul_Xo (w : V) (A : Op V) : ‖A * Xo w‖ ≤ ‖A‖ := by
  calc _ ≤ ‖A‖ * ‖Xo w‖ := norm_mul_le _ _
    _ ≤ ‖A‖ * 1 := by gcongr; exact norm_Xo w
    _ = _ := mul_one _

/-- part with `X` or `Y` on `w` -/
def off (w : V) (A : Op V) : Op V := fun x y => if x w = y w then 0 else A x y
/-- part with `Z` on `w` -/
def dz (w : V) (A : Op V) : Op V := fun x y => if x w = y w then (A x y - A (flip w x) (flip w y)) / 2 else 0

lemma norm_half_add (A B : Op V) : ‖(1/2 : ℂ) • (A + B)‖ ≤ (‖A‖ + ‖B‖) / 2 := by
  rw [norm_smul]; norm_num; nlinarith [norm_add_le A B]
lemma norm_half_sub (A B : Op V) : ‖(1/2 : ℂ) • (A - B)‖ ≤ (‖A‖ + ‖B‖) / 2 := by
  rw [norm_smul]; norm_num; nlinarith [norm_sub_le A B]
lemma off_eq (w : V) (A : Op V) : off w A = (1/2 : ℂ) • (A - cZ w A) := by
  ext x y; cases hx : x w <;> cases hy : y w <;> simp [off, cZ, hx, hy, sg] <;> ring
lemma deph1_eq (w : V) (A : Op V) : deph {w} A = (1/2 : ℂ) • (A + cZ w A) := by
  ext x y; cases hx : x w <;> cases hy : y w <;> simp [deph, cZ, hx, hy, sg] <;> ring
lemma dz_eq (w : V) (A : Op V) : dz w A = (1/2 : ℂ) • (deph {w} A - cX w (deph {w} A)) := by
  ext x y; by_cases h : x w = y w <;> simp [dz, deph, cX, h]; ring
lemma norm_off (w : V) (A : Op V) : ‖off w A‖ ≤ ‖A‖ := by
  rw [off_eq]; linarith [norm_half_sub A (cZ w A), norm_cZ w A]
lemma norm_deph1 (w : V) (A : Op V) : ‖deph {w} A‖ ≤ ‖A‖ := by
  rw [deph1_eq]; linarith [norm_half_add A (cZ w A), norm_cZ w A]
lemma norm_dz (w : V) (A : Op V) : ‖dz w A‖ ≤ ‖A‖ := by
  rw [dz_eq]; linarith [norm_half_sub (deph {w} A) (cX w (deph {w} A)), norm_cX w (deph {w} A), norm_deph1 w A]
lemma deph_empty (A : Op V) : deph ∅ A = A := by ext x y; simp [deph]
lemma deph_insert (w : V) (T : Finset V) (A : Op V) : deph (insert w T) A = deph {w} (deph T A) := by
  ext x y; simp only [deph, mem_insert, forall_eq_or_imp, mem_singleton, forall_eq]
  by_cases h : x w = y w <;> simp [h]
lemma norm_deph (T : Finset V) (A : Op V) : ‖deph T A‖ ≤ ‖A‖ := by
  induction T using Finset.induction_on with
  | empty => rw [deph_empty]
  | insert w T _ ih => rw [deph_insert]; exact (norm_deph1 _ _).trans ih

/-- cost layer with phase function `θ` -/
def cost (θ : (V → Bool) → ℝ) : Op V := diagonal fun x => Complex.exp (Complex.I * θ x)
lemma cost_star_mul (θ : (V → Bool) → ℝ) : star (cost θ) * cost θ = 1 := by
  rw [cost, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext x
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp
lemma norm_cost (θ : (V → Bool) → ℝ) : ‖cost θ‖ ≤ 1 := norm_le_one_of_star_mul _ (cost_star_mul θ)
/-- `D† A D` -/
def cD (θ : (V → Bool) → ℝ) (A : Op V) : Op V := star (cost θ) * A * cost θ
lemma cD_apply (θ : (V → Bool) → ℝ) (A : Op V) (x y) :
    cD θ A x y = Complex.exp (Complex.I * (θ y - θ x)) * A x y := by
  simp only [cD, cost, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul,
    Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2; simp; ring
lemma norm_star_cost (θ : (V → Bool) → ℝ) : ‖star (cost θ)‖ ≤ 1 := by rw [norm_star]; exact norm_cost θ
lemma norm_cD (θ : (V → Bool) → ℝ) (A : Op V) : ‖cD θ A‖ ≤ ‖A‖ := norm_conj_le (norm_star_cost θ) (norm_cost θ) A

/-- one-qubit mixer entry -/
def mx (β : ℝ) (a b : Bool) : ℂ := if a = b then (Real.cos β : ℂ) else -Complex.I * (Real.sin β : ℂ)
/-- mixer layer `∏ exp(-i β X_w)` -/
def mixer (β : ℝ) : Op V := fun x y => ∏ v, mx β (x v) (y v)
/-- mixer on all nodes except `w` -/
def mixer' (w : V) (β : ℝ) : Op V := fun x y => if x w = y w then ∏ v ∈ univ.erase w, mx β (x v) (y v) else 0
/-- mixer on `w` -/
def mixer1 (w : V) (β : ℝ) : Op V := (Real.cos β : ℂ) • (1 : Op V) - (Complex.I * Real.sin β) • Xo w

lemma mixer_star_mul (β : ℝ) : star (mixer β : Op V) * mixer β = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply, mixer, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v (b : Bool) => star (mx β b (x v)) * mx β b (y v))]
  have key : ∀ a b : Bool, ∑ c : Bool, star (mx β c a) * mx β c b = if a = b then 1 else 0 := by
    have h : (Real.cos β : ℂ) * Real.cos β + Real.sin β * Real.sin β = 1 := by
      norm_cast; nlinarith [Real.sin_sq_add_cos_sq β]
    intro a b
    cases a <;> cases b <;> simp only [Fintype.sum_bool, mx] <;> simp [Complex.conj_ofReal, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
      (try linear_combination h) <;> (try linear_combination h - (Real.sin β : ℂ)^2 * (Complex.I_sq)) <;> ring_nf <;> (try rw [Complex.I_sq]) <;> (try linear_combination h)
  simp only [key, Matrix.one_apply, Finset.prod_ite_zero, prod_const_one, mem_univ, true_implies, funext_iff]

/-! ### The mixer, one node at a time -/
/-- `M† A M` -/
def cM (β : ℝ) (A : Op V) : Op V := star (mixer β) * A * mixer β
/-- conjugation with the mixers on all nodes except `w` -/
def cM' (w : V) (β : ℝ) (A : Op V) : Op V := star (mixer' w β) * A * mixer' w β
/-- conjugation with the mixer on `w` -/
def cm1 (w : V) (β : ℝ) (B : Op V) : Op V := fun x y =>
  (Real.cos β : ℂ) ^ 2 * B x y + (Real.sin β : ℂ) ^ 2 * B (flip w x) (flip w y)
    + Complex.I * Real.sin β * Real.cos β * (B (flip w x) y - B x (flip w y))

lemma mixer_split (w : V) (β : ℝ) : (mixer β : Op V) = mixer' w β * mixer1 w β := by
  ext x y
  have h1 : (mixer' w β * mixer1 w β) x y
      = (Real.cos β : ℂ) * mixer' w β x y - Complex.I * Real.sin β * mixer' w β x (flip w y) := by
    simp only [mixer1, mul_sub, mul_smul_comm, mul_one, Matrix.sub_apply, Matrix.smul_apply, mul_Xo, smul_eq_mul]
  rw [h1]
  have h2 : ∀ v ∈ univ.erase w, mx β (x v) (flip w y v) = mx β (x v) (y v) := fun v hv => by
    rw [flip_ne (ne_of_mem_erase hv)]
  simp only [mixer, mixer', flip_self]
  rw [← Finset.mul_prod_erase univ _ (mem_univ w), Finset.prod_congr rfl h2]
  cases x w <;> cases y w <;> simp [mx]

lemma mixer1_unit (w : V) (β : ℝ) : mixer1 w β * star (mixer1 w β) = 1 := by
  have h : (Real.cos β : ℂ) * Real.cos β + Real.sin β * Real.sin β = 1 := by
    norm_cast; nlinarith [Real.sin_sq_add_cos_sq β]
  have hs : star (mixer1 w β) = (Real.cos β : ℂ) • (1 : Op V) + (Complex.I * Real.sin β) • Xo w := by
    simp [mixer1, star_sub, star_smul, Xo_star, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
  rw [hs, mixer1]
  simp only [sub_mul, mul_add, smul_mul_smul_comm, Xo_sq, mul_one, one_mul]
  have hI : Complex.I * (Real.sin β : ℂ) * (Complex.I * Real.sin β) = -(Real.sin β * Real.sin β) := by
    linear_combination (Real.sin β * Real.sin β : ℂ) * Complex.I_sq
  rw [hI]
  trans ((Real.cos β : ℂ) * Real.cos β + Real.sin β * Real.sin β) • (1 : Op V)
  · module
  · rw [h, one_smul]

lemma norm_mixer' (w : V) (β : ℝ) : ‖(mixer' w β : Op V)‖ ≤ 1 := by
  have : (mixer' w β : Op V) = mixer β * star (mixer1 w β) := by
    rw [mixer_split w, mul_assoc, mixer1_unit, mul_one]
  apply norm_le_one_of_star_mul
  rw [this, star_mul, star_star, mul_assoc, ← mul_assoc (star (mixer β)), mixer_star_mul, one_mul, mixer1_unit]
lemma norm_mixer (β : ℝ) : ‖(mixer β : Op V)‖ ≤ 1 := norm_le_one_of_star_mul _ (mixer_star_mul β)
lemma norm_cM (β : ℝ) (A : Op V) : ‖cM β A‖ ≤ ‖A‖ :=
  norm_conj_le (by rw [norm_star]; exact norm_mixer β) (norm_mixer β) A
lemma norm_cM' (w : V) (β : ℝ) (A : Op V) : ‖cM' w β A‖ ≤ ‖A‖ :=
  norm_conj_le (by rw [norm_star]; exact norm_mixer' w β) (norm_mixer' w β) A

lemma cM_split (w : V) (β : ℝ) (A : Op V) : cM β A = cm1 w β (cM' w β A) := by
  have h : cM β A = star (mixer1 w β) * cM' w β A * mixer1 w β := by
    rw [cM, cM', mixer_split w, star_mul]; simp only [mul_assoc]
  rw [h]
  have hs : star (mixer1 w β) = (Real.cos β : ℂ) • (1 : Op V) + (Complex.I * Real.sin β) • Xo w := by
    simp [mixer1, star_sub, star_smul, Xo_star, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
  rw [hs, mixer1]
  generalize cM' w β A = B
  ext x y
  simp only [mul_sub, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, mul_Xo, Xo_mul, smul_eq_mul, cm1]
  linear_combination (-(Real.sin β : ℂ) ^ 2 * B (flip w x) (flip w y)) * Complex.I_sq

lemma mixer'_Xo (w : V) (β : ℝ) : Xo w * mixer' w β = mixer' w β * Xo w := by
  ext x y
  rw [Xo_mul, mul_Xo]
  simp only [mixer', flip_self]
  have h : ∀ v ∈ univ.erase w, mx β (flip w x v) (y v) = mx β (x v) (flip w y v) := fun v hv => by
    rw [flip_ne (ne_of_mem_erase hv), flip_ne (ne_of_mem_erase hv)]
  rw [Finset.prod_congr rfl h]
  cases x w <;> cases y w <;> simp
lemma mixer'_Zo (w : V) (β : ℝ) : Zo w * mixer' w β = mixer' w β * Zo w := by
  ext x y
  rw [Zo_mul, mul_Zo]
  by_cases h : x w = y w <;> simp [mixer', h, mul_comm]
lemma cX_cM' (w : V) (β : ℝ) (A : Op V) : cX w (cM' w β A) = cM' w β (cX w A) := by
  have h := mixer'_Xo w β (V := V)
  have h' : star (mixer' w β) * Xo w = Xo w * star (mixer' w β) := by
    have := congrArg star h; simpa [star_mul, Xo_star] using this
  simp only [cX_eq, cM', mul_assoc]; rw [← h]; simp only [← mul_assoc]; rw [h']
lemma cZ_cM' (w : V) (β : ℝ) (A : Op V) : cZ w (cM' w β A) = cM' w β (cZ w A) := by
  have h := mixer'_Zo w β (V := V)
  have h' : star (mixer' w β) * Zo w = Zo w * star (mixer' w β) := by
    have := congrArg star h; simpa [star_mul, Zo_star] using this
  simp only [cZ_eq, cM', mul_assoc]; rw [← h]; simp only [← mul_assoc]; rw [h']
lemma cM'_smul (w : V) (β : ℝ) (c : ℂ) (A : Op V) : cM' w β (c • A) = c • cM' w β A := by simp [cM']
lemma cM'_sub (w : V) (β : ℝ) (A B : Op V) : cM' w β (A - B) = cM' w β A - cM' w β B := by simp [cM', mul_sub, sub_mul]
lemma cM'_add (w : V) (β : ℝ) (A B : Op V) : cM' w β (A + B) = cM' w β A + cM' w β B := by simp [cM', mul_add, add_mul]
lemma off_cM' (w : V) (β : ℝ) (A : Op V) : off w (cM' w β A) = cM' w β (off w A) := by
  rw [off_eq, off_eq, cZ_cM', cM'_smul, cM'_sub]
lemma deph1_cM' (w : V) (β : ℝ) (A : Op V) : deph {w} (cM' w β A) = cM' w β (deph {w} A) := by
  rw [deph1_eq, deph1_eq, cZ_cM', cM'_smul, cM'_add]
lemma dz_cM' (w : V) (β : ℝ) (A : Op V) : dz w (cM' w β A) = cM' w β (dz w A) := by
  rw [dz_eq, dz_eq, deph1_cM', cX_cM', cM'_smul, cM'_sub]

/-! ### What the mixer of `w` does to the parts of an operator -/
/-- `X` and `Y` part after the mixer, as far as it comes from the `X` and `Y` part -/
def oo (w : V) (β : ℝ) (B : Op V) : Op V :=
  ((1 + Real.cos (2*β) : ℝ) / 2 : ℂ) • off w B + ((1 - Real.cos (2*β) : ℝ) / 2 : ℂ) • cX w (off w B)
/-- `Z` part that comes from the `Y` part -/
def oz (w : V) (B : Op V) : Op V := (1/2 : ℂ) • (Xo w * off w B - off w B * Xo w)

lemma dbl (β : ℝ) : (Real.cos (2*β) : ℂ) = (Real.cos β : ℂ)^2 - (Real.sin β : ℂ)^2 ∧
    (Real.sin (2*β) : ℂ) = 2 * Real.sin β * Real.cos β ∧ (Real.cos β : ℂ)^2 + (Real.sin β : ℂ)^2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_cast
  · rw [Real.cos_two_mul']
  · rw [Real.sin_two_mul]
  · exact Real.cos_sq_add_sin_sq β

lemma off_cm1 (w : V) (β : ℝ) (B : Op V) :
    off w (cm1 w β B) = oo w β B + (-(Complex.I * Real.sin (2*β))) • (dz w B * Xo w) := by
  obtain ⟨h1, h2, h3⟩ := dbl β
  ext x y
  simp only [oo, Matrix.add_apply, Matrix.smul_apply, mul_Xo, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
  rw [h1, h2]
  by_cases h : x w = y w
  · simp [off, cX, dz, h]
  · have h' : x w = !y w := by revert h; cases x w <;> cases y w <;> simp
    simp only [off, cX, dz, cm1, flip_self, flip_flip, h', Bool.not_eq_self, Bool.not_not, ite_false, ite_true, Bool.eq_not_self]
    linear_combination ((B x y)/2 + B (flip w x) (flip w y)/2) * h3
lemma dz_cm1 (w : V) (β : ℝ) (B : Op V) :
    dz w (cm1 w β B) = (Real.cos (2*β) : ℂ) • dz w B + (Complex.I * Real.sin (2*β)) • oz w B := by
  obtain ⟨h1, h2, h3⟩ := dbl β
  ext x y
  simp only [oz, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, mul_Xo, Xo_mul, smul_eq_mul]
  rw [h1, h2]
  by_cases h : x w = y w
  · simp [off, dz, cm1, h]; ring
  · have h' : x w = !y w := by revert h; cases x w <;> cases y w <;> simp
    simp [off, dz, h']
/-- part without `X`, `Y`, `Z` on `w` -/
def eI (w : V) (A : Op V) : Op V := (1/2 : ℂ) • (deph {w} A + cX w (deph {w} A))
lemma deph1_split (w : V) (A : Op V) : deph {w} A = eI w A + dz w A := by rw [eI, dz_eq]; module
lemma eI_cm1 (w : V) (β : ℝ) (B : Op V) : eI w (cm1 w β B) = eI w B := by
  obtain ⟨h1, h2, h3⟩ := dbl β
  ext x y
  simp only [eI, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : x w = y w
  · simp [deph, cX, cm1, h, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (B x y + B (flip w x) (flip w y)) * h3
  · simp [deph, cX, h]

lemma norm_oo (w : V) (β : ℝ) (B : Op V) : ‖oo w β B‖ ≤ ‖off w B‖ := by
  have h1 := Real.cos_le_one (2*β); have h2 := Real.neg_one_le_cos (2*β)
  have e1 : ‖((1 + Real.cos (2*β) : ℝ) / 2 : ℂ)‖ = (1 + Real.cos (2*β)) / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; norm_num
  have e2 : ‖((1 - Real.cos (2*β) : ℝ) / 2 : ℂ)‖ = (1 - Real.cos (2*β)) / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, e1, e2]
  nlinarith [norm_cX w (off w B), norm_nonneg (off w B)]
lemma norm_Xo_mul (w : V) (A : Op V) : ‖Xo w * A‖ ≤ ‖A‖ := by
  calc _ ≤ ‖Xo w‖ * ‖A‖ := norm_mul_le _ _
    _ ≤ 1 * ‖A‖ := by gcongr; exact norm_Xo w
    _ = _ := one_mul _
lemma norm_oz (w : V) (B : Op V) : ‖oz w B‖ ≤ ‖off w B‖ := by
  rw [oz]; linarith [norm_half_sub (Xo w * off w B) (off w B * Xo w), norm_mul_Xo w (off w B), norm_Xo_mul w (off w B)]
lemma norm_eI (w : V) (A : Op V) : ‖eI w A‖ ≤ ‖A‖ := by
  rw [eI]; linarith [norm_half_add (deph {w} A) (cX w (deph {w} A)), norm_cX w (deph {w} A), norm_deph1 w A]

/-! ### The arc lemma and the cost layer -/
lemma norm_exp_sub_cos {ψ α : ℝ} (h : |ψ| ≤ α) (hα : α ≤ Real.pi / 2) :
    ‖Complex.exp (Complex.I * ψ) - (Real.cos α : ℂ)‖ ≤ Real.sin α := by
  have h0 : 0 ≤ α := (abs_nonneg ψ).trans h
  have hc : Real.cos α ≤ Real.cos ψ := by
    rw [← Real.cos_abs ψ]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ψ) (by linarith [Real.pi_pos]) h
  have hc0 : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα⟩
  have hs : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have e : Complex.exp (Complex.I * ψ) - (Real.cos α : ℂ) = ((Real.cos ψ - Real.cos α : ℝ) : ℂ) + (Real.sin ψ : ℝ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]; push_cast; ring
  rw [e, Complex.norm_add_mul_I]
  apply Real.sqrt_le_iff.mpr ⟨hs, ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq ψ, Real.sin_sq_add_cos_sq α]

/-- `sin(min(π/2, α))`, the function in all bounds -/
def arc (α : ℝ) : ℝ := Real.sin (min (Real.pi/2) α)
lemma arc_nonneg {α : ℝ} (h : 0 ≤ α) : 0 ≤ arc α :=
  Real.sin_nonneg_of_nonneg_of_le_pi (le_min (by positivity) h) ((min_le_left _ _).trans (by linarith [Real.pi_pos]))

/-- the paper's Lemma 9 for a diagonal unitary `g = u * exp(i ψ)`, `|ψ| ≤ α`; `A` need not be Hermitian -/
lemma arc_lemma (φ ψ : (V → Bool) → ℝ) (u : ℂ) (α : ℝ) (hu : ‖u‖ = 1)
    (h : ∀ x, Complex.exp (Complex.I * φ x) = u * Complex.exp (Complex.I * ψ x)) (hψ : ∀ x, |ψ x| ≤ α) (A : Op V) :
    ‖A - cD φ A‖ ≤ 2 * ‖A‖ * arc α := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ‖cost φ - ζ • (1 : Op V)‖ ≤ arc α := by
    have h0 : 0 ≤ α := (abs_nonneg _).trans (hψ fun _ => false)
    rcases le_total α (Real.pi/2) with hα | hα
    · refine ⟨u * Real.cos α, ?_⟩
      have : cost φ - (u * (Real.cos α : ℂ)) • (1 : Op V) = diagonal fun x => Complex.exp (Complex.I * φ x) - u * Real.cos α := by
        rw [cost, smul_one_eq_diagonal, diagonal_sub]
      rw [this, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (arc_nonneg h0)]
      intro x
      rw [h x, ← mul_sub, norm_mul, hu, one_mul, arc, min_eq_right hα]
      exact norm_exp_sub_cos (hψ x) hα
    · refine ⟨0, ?_⟩
      rw [zero_smul, sub_zero, arc, min_eq_left hα, Real.sin_pi_div_two]; exact norm_cost φ
  have e : A - cD φ A = star (cost φ) * ((cost φ - ζ • (1 : Op V)) * A - A * (cost φ - ζ • (1 : Op V))) := by
    simp only [cD, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, ← mul_assoc, cost_star_mul]; abel
  rw [e]
  calc _ ≤ ‖star (cost φ)‖ * (‖cost φ - ζ • (1 : Op V)‖ * ‖A‖ + ‖A‖ * ‖cost φ - ζ • (1 : Op V)‖) :=
        (norm_mul_le _ _).trans (by gcongr; exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
    _ ≤ 1 * (arc α * ‖A‖ + ‖A‖ * arc α) := by gcongr; exact norm_star_cost φ
    _ = _ := by ring

/-! ### Phases of the cost layers -/
/-- phase of a cost layer: `W a b` is (link weight) * (cost angle), symmetric; every link is counted once -/
def phase (W : V → V → ℝ) (x : V → Bool) : ℝ := (∑ a, ∑ b, if x a ≠ x b then W a b else 0) / 2
/-- change of the phase when the bit of `w` is flipped -/
def dph (W : V → V → ℝ) (w : V) (x : V → Bool) : ℝ := phase W (flip w x) - phase W x
/-- partial sum of the phase change over a set of neighbours -/
def lsum (t : V → ℝ) (w : V) (N : Finset V) (x : V → Bool) : ℝ := ∑ b ∈ N, t b * (sg (x b) * sg (x w))

lemma ne_sg (a b : Bool) (r : ℝ) : (if a ≠ b then r else 0) = r * (1 - sg a * sg b) / 2 := by
  cases a <;> cases b <;> simp [sg] <;> ring
lemma dph_eq (W : V → V → ℝ) (hs : ∀ a b, W a b = W b a) (h0 : ∀ a, W a a = 0) (w : V) (x : V → Bool) :
    dph W w x = lsum (W w) w univ x := by
  have hf : ∀ a, sg (flip w x a) = sg (x a) - (if a = w then 2 * sg (x w) else 0) := by
    intro a; by_cases h : a = w
    · subst h; simp; ring
    · simp [h]
  simp only [dph, phase, ne_sg, hf, lsum]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  have : ∀ a, (∑ b, W a b * (1 - (sg (x a) - if a = w then 2 * sg (x w) else 0) * (sg (x b) - if b = w then 2 * sg (x w) else 0)) / 2
      - ∑ b, W a b * (1 - sg (x a) * sg (x b)) / 2)
      = (if a = w then ∑ b, W w b * (sg (x b) * sg (x w)) else 0) + W w a * (sg (x a) * sg (x w)) := by
    intro a
    rw [← Finset.sum_sub_distrib]
    have e : ∀ b, (W a b * (1 - (sg (x a) - if a = w then 2 * sg (x w) else 0) * (sg (x b) - if b = w then 2 * sg (x w) else 0)) / 2
        - W a b * (1 - sg (x a) * sg (x b)) / 2)
        = (if a = w then W w b * (sg (x b) * sg (x w)) else 0) + (if b = w then (if a = w then 0 else W a w * (sg (x a) * sg (x w))) else 0) := by
      intro b
      by_cases ha : a = w <;> by_cases hb : b = w
      · subst ha; subst hb; simp [h0]
      · subst ha; simp [hb]; ring
      · subst hb; simp [ha]; ring
      · simp [ha, hb]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
    by_cases ha : a = w
    · subst ha; simp [h0]
    · simp [ha, hs a w]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  ring

/-- distance of `x` to the multiples of `T` -/
def near (T x : ℝ) : ℝ := |x - T * round (x / T)|
lemma exp_pi_int (n : ℤ) (a b : Bool) :
    Complex.exp (Complex.I * ((Real.pi * n * (sg a * sg b) : ℝ) : ℂ)) = Complex.exp (Complex.I * ((Real.pi * n : ℝ) : ℂ)) := by
  have h : sg a * sg b = 1 ∨ sg a * sg b = -1 := by cases a <;> cases b <;> simp [sg]
  rcases h with h | h
  · rw [h, mul_one]
  · rw [h, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩
lemma abs_sg2 (a b : Bool) : |sg a * sg b| = 1 := by cases a <;> cases b <;> simp [sg]

/-- the phases `lsum` lie, up to a common factor, on an arc of half-angle `∑ near π (t b)` -/
lemma lsum_arc (t : V → ℝ) (w : V) (N : Finset V) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ ψ : (V → Bool) → ℝ,
    (∀ x, Complex.exp (Complex.I * lsum t w N x) = u * Complex.exp (Complex.I * ψ x)) ∧ ∀ x, |ψ x| ≤ ∑ b ∈ N, near Real.pi (t b) := by
  induction N using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun _ => 0, by simp [lsum], by simp⟩
  | insert a N ha ih =>
    obtain ⟨u, hu, ψ, h1, h2⟩ := ih
    set n := round (t a / Real.pi)
    refine ⟨Complex.exp (Complex.I * ((Real.pi * n : ℝ) : ℂ)) * u, ?_, fun x => (t a - Real.pi * n) * (sg (x a) * sg (x w)) + ψ x, ?_, ?_⟩
    · rw [norm_mul, hu, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    · intro x
      have : lsum t w (insert a N) x = Real.pi * n * (sg (x a) * sg (x w)) + (t a - Real.pi * n) * (sg (x a) * sg (x w)) + lsum t w N x := by
        rw [lsum, Finset.sum_insert ha, lsum]; ring
      rw [this, Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add, Complex.exp_add, Complex.exp_add, h1 x, exp_pi_int, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    · intro x
      rw [Finset.sum_insert ha]
      refine (abs_add_le _ _).trans (add_le_add ?_ (h2 x))
      rw [abs_mul, abs_sg2, mul_one]; exact le_refl _

/-! ### Cost layer and the parts of an operator -/
lemma cD_sub (θ : (V → Bool) → ℝ) (A B : Op V) : cD θ (A - B) = cD θ A - cD θ B := by simp [cD, mul_sub, sub_mul]
lemma cD_add (θ : (V → Bool) → ℝ) (A B : Op V) : cD θ (A + B) = cD θ A + cD θ B := by simp [cD, mul_add, add_mul]
lemma cD_smul (θ : (V → Bool) → ℝ) (c : ℂ) (A : Op V) : cD θ (c • A) = c • cD θ A := by simp [cD]
lemma deph_cD (θ : (V → Bool) → ℝ) (T : Finset V) (A : Op V) : deph T (cD θ A) = cD θ (deph T A) := by
  ext x y; simp only [deph, cD_apply]; split <;> simp
lemma off_cD (θ : (V → Bool) → ℝ) (w : V) (A : Op V) : off w (cD θ A) = cD θ (off w A) := by
  ext x y; simp only [off, cD_apply]; split <;> simp
lemma cX_cD (W : V → V → ℝ) (w : V) (A : Op V) : cX w (cD (phase W) A) = cD (phase W) (cD (dph W w) (cX w A)) := by
  ext x y; simp only [cX, cD_apply, dph]
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
lemma dz_cD_norm (W : V → V → ℝ) (w : V) (B : Op V) (κ : ℝ)
    (h : ‖deph {w} B - cD (dph W w) (deph {w} B)‖ ≤ κ) : ‖dz w (cD (phase W) B)‖ ≤ κ / 2 + ‖dz w B‖ := by
  set b := deph {w} B with hb
  have e : dz w (cD (phase W) B) = cD (phase W) ((1/2 : ℂ) • (b - cD (dph W w) b) + cD (dph W w) (dz w B)) := by
    rw [dz_eq, deph_cD, cX_cD, ← hb, dz_eq, ← hb, cD_add, cD_smul, cD_smul, cD_smul, cD_sub, cD_sub, cD_sub]; module
  rw [e]
  refine (norm_cD _ _).trans ((norm_add_le _ _).trans (add_le_add ?_ (norm_cD _ _)))
  rw [norm_smul]; norm_num; linarith
lemma eI_cD_norm (W : V → V → ℝ) (w : V) (Q : Op V) (hQ : deph {w} Q = Q) (hX : cX w Q = -Q) (κ : ℝ)
    (h : ‖Q - cD (dph W w) Q‖ ≤ 2 * κ) : ‖eI w (cD (phase W) Q)‖ ≤ κ := by
  have e : eI w (cD (phase W) Q) = cD (phase W) ((1/2 : ℂ) • (Q - cD (dph W w) Q)) := by
    rw [eI, deph_cD, hQ, cX_cD, hX, cD_smul, cD_sub, show (-Q) = (0 : Op V) - Q by simp, cD_sub, cD_sub]
    simp [cD]; module
  rw [e]
  refine (norm_cD _ _).trans ?_
  rw [norm_smul]; norm_num; linarith

/-! ### Locality -/
/-- `A` acts as the identity on `a` -/
def Triv (a : V) (A : Op V) : Prop := (∀ x y, x a ≠ y a → A x y = 0) ∧ cX a A = A
lemma triv_off {a : V} {A : Op V} (h : Triv a A) : off a A = 0 := by
  ext x y; by_cases e : x a = y a <;> simp [off, e, h.1 x y]
lemma triv_dz {a : V} {A : Op V} (h : Triv a A) : dz a A = 0 := by
  ext x y
  have := congrFun (congrFun h.2 x) y
  simp only [cX] at this
  by_cases e : x a = y a <;> simp [dz, e, this]
lemma triv_iff {a : V} {A : Op V} : Triv a A ↔ cZ a A = A ∧ cX a A = A := by
  constructor
  · rintro ⟨h, h'⟩; refine ⟨?_, h'⟩
    ext x y; by_cases e : x a = y a
    · simp only [cZ, e]; rw [← Complex.ofReal_mul, sg_sq]; simp
    · simp [cZ, h x y e]
  · rintro ⟨h, h'⟩; refine ⟨fun x y e => ?_, h'⟩
    have := congrFun (congrFun h x) y
    have e' : x a = !y a := by revert e; cases x a <;> cases y a <;> simp
    simp only [cZ, e', sg_not] at this
    have h1 : (sg (y a) : ℂ) * sg (y a) = 1 := by rw [← Complex.ofReal_mul, sg_sq]; simp
    push_cast at this
    have h2 : (2 : ℂ) * A x y = 0 := by linear_combination (-1 : ℂ) * this - A x y * h1
    simpa using h2
lemma triv_cM {a : V} {A : Op V} (h : Triv a A) (β : ℝ) : Triv a (cM β A) := by
  obtain ⟨_, _, h3⟩ := dbl β
  have h1 : Triv a (cM' a β A) := by
    rw [triv_iff] at h ⊢; exact ⟨by rw [cZ_cM', h.1], by rw [cX_cM', h.2]⟩
  have h2 : cm1 a β (cM' a β A) = cM' a β A := by
    generalize cM' a β A = B at h1 ⊢
    have e : ∀ x y, B (flip a x) (flip a y) = B x y := fun x y => congrFun (congrFun h1.2 x) y
    ext x y
    have e2 : B (flip a x) y = B x (flip a y) := by rw [← e x (flip a y), flip_flip]
    simp only [cm1, e, e2]; linear_combination (B x y) * h3
  rw [cM_split a, h2]; exact h1
lemma cX_deph (a : V) (T : Finset V) (A : Op V) : cX a (deph T A) = deph T (cX a A) := by
  ext x y
  have : (∀ w ∈ T, flip a x w = flip a y w) ↔ ∀ w ∈ T, x w = y w := by
    refine forall₂_congr fun w _ => ?_
    by_cases h : w = a
    · subst h; simp
    · simp [h]
  simp only [cX, deph, this]
lemma triv_deph {a : V} {A : Op V} (h : Triv a A) (T : Finset V) : Triv a (deph T A) :=
  ⟨fun x y e => by simp [deph, h.1 x y e], by rw [cX_deph, h.2]⟩
/-- conjugation with a diagonal unitary whose phase only depends on nodes on which `A` acts trivially -/
lemma cD_of_zero (A : Op V) (φ : (V → Bool) → ℝ) (h : ∀ x y, A x y ≠ 0 → φ x = φ y) : cD φ A = A := by
  ext x y; rw [cD_apply]
  by_cases e : A x y = 0
  · simp [e]
  · simp [h x y e]
lemma triv_cD {a : V} {A : Op V} (W : V → V → ℝ) (hs : ∀ a b, W a b = W b a) (h0 : ∀ a, W a a = 0)
    (h : Triv a A) (hn : ∀ b, W a b ≠ 0 → ∀ x y, x b ≠ y b → A x y = 0) : Triv a (cD (phase W) A) := by
  refine ⟨fun x y e => by rw [cD_apply, h.1 x y e, mul_zero], ?_⟩
  rw [cX_cD, h.2, cD_of_zero A]
  intro x y hA
  have ha : x a = y a := by by_contra e; exact hA (h.1 x y e)
  rw [dph_eq W hs h0, dph_eq W hs h0, lsum, lsum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : W a b = 0
  · simp [hb]
  · have : x b = y b := by by_contra e; exact hA (hn b hb x y e)
    rw [this, ha]

/-! ### The state after the first cost layer -/
/-- `⟨a| B |b⟩` -/
def qf (a : (V → Bool) → ℂ) (B : Op V) (b : (V → Bool) → ℂ) : ℂ := ∑ x, ∑ y, star (a x) * B x y * b y
/-- squared length -/
def nsq (a : (V → Bool) → ℂ) : ℝ := ∑ x, ‖a x‖ ^ 2
lemma nsq_nonneg (a : (V → Bool) → ℂ) : 0 ≤ nsq a := Finset.sum_nonneg fun _ _ => by positivity

lemma qf_norm (a b : (V → Bool) → ℂ) (B : Op V) : ‖qf a B b‖ ≤ ‖B‖ * Real.sqrt (nsq a * nsq b) := by
  have e : qf a B b = inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ (V → Bool)) (WithLp.toLp 2 (B *ᵥ b)) := by
    simp only [qf, PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, RCLike.star_def]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have na : ∀ a : (V → Bool) → ℂ, ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (V → Bool))‖ = Real.sqrt (nsq a) := fun a => by
    rw [EuclideanSpace.norm_eq]; rfl
  have hB : ‖(WithLp.toLp 2 (B *ᵥ b) : EuclideanSpace ℂ (V → Bool))‖ ≤ ‖B‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ (V → Bool))‖ :=
    Matrix.l2_opNorm_mulVec B (WithLp.toLp 2 b)
  rw [e, Real.sqrt_mul (nsq_nonneg a), ← na a, ← na b]
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [norm_nonneg (WithLp.toLp 2 a : EuclideanSpace ℂ (V → Bool))]

lemma qf_sub_right (a b c : (V → Bool) → ℂ) (B : Op V) (t : ℂ) : qf a B (fun x => b x - t * c x) = qf a B b - t * qf a B c := by
  simp only [qf, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
lemma qf_star (a : (V → Bool) → ℂ) (B : Op V) (h : star B = B) : star (qf a B a) = qf a B a := by
  have hB : ∀ x y, star (B y x) = B x y := fun x y => by rw [← Matrix.star_apply, h]
  simp only [qf, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hB]; ring
/-- overlap `Re ⟨a|b⟩` -/
def ov (a b : (V → Bool) → ℂ) : ℝ := ∑ x, (star (a x) * b x).re
lemma nsq_lin (a b : (V → Bool) → ℂ) (t : ℝ) : nsq (fun x => b x - t * a x) = nsq b - 2 * t * ov a b + t ^ 2 * nsq a := by
  simp only [nsq, ov, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def]
  simp; ring

/-- an imaginary matrix element between unit vectors (step 3 of the proof of Theorem 8) -/
lemma qf_imag (a b : (V → Bool) → ℂ) (Q : Op V) (hQ : star Q = Q) (ha : nsq a = 1) (hb : nsq b = 1)
    (hr : (qf a Q b).re = 0) : ‖qf a Q b‖ ≤ ‖Q‖ * Real.sqrt (1 - ov a b ^ 2) := by
  set t := ov a b
  have h1 := qf_norm a (fun x => b x - (t : ℂ) * a x) Q
  rw [nsq_lin, ha, hb, qf_sub_right] at h1
  have him : (qf a Q a).im = 0 := by
    have := congrArg Complex.im (qf_star a Q hQ); simp at this; linarith
  have h2 : ‖qf a Q b‖ = |(qf a Q b - t * qf a Q a).im| := by
    have : qf a Q b = (qf a Q b).im * Complex.I := Complex.ext (by simp [hr]) (by simp)
    have h3 : (qf a Q b - t * qf a Q a).im = (qf a Q b).im := by simp [him]
    rw [h3]; nth_rw 1 [this]; simp
  rw [h2]
  refine (Complex.abs_im_le_norm _).trans (h1.trans (le_of_eq ?_))
  congr 2; change 1 * (1 - 2 * t * t + t ^ 2 * 1) = 1 - t ^ 2; ring
/-- difference of two pure states -/
lemma qf_diff (a b : (V → Bool) → ℂ) (Q : Op V) (ha : nsq a = 1) (hb : nsq b = 1) :
    ‖qf a Q a - qf b Q b‖ ≤ 2 * (‖Q‖ * Real.sqrt (1 - ov a b ^ 2)) := by
  have hc : ov a b ^ 2 ≤ 1 := by
    have h1 := nsq_nonneg (fun x => b x - ((1 : ℝ) : ℂ) * a x); have h2 := nsq_nonneg (fun x => b x - ((-1 : ℝ) : ℂ) * a x)
    rw [nsq_lin, ha, hb] at h1 h2; nlinarith
  set m := fun x => b x - ((1 : ℝ) : ℂ) * a x
  set s := fun x => b x - ((-1 : ℝ) : ℂ) * a x
  have e : qf a Q a - qf b Q b = -(1/2) * (qf m Q s + qf s Q m) := by
    simp only [qf, m, s, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp; ring
  have hp : nsq m * nsq s = 2 ^ 2 * (1 - ov a b ^ 2) := by simp only [m, s, nsq_lin, ha, hb]; ring
  have h1 := qf_norm m s Q; have h2 := qf_norm s m Q
  rw [mul_comm (nsq s)] at h2
  rw [hp, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at h1 h2
  rw [e, norm_mul]; norm_num
  linarith [norm_add_le (qf m Q s) (qf s Q m)]

/-- expectation in the state `|+…+⟩` -/
def ev (A : Op V) : ℂ := (∑ x, ∑ y, A x y) / 2 ^ Fintype.card V
/-- amplitudes of the state after the first cost layer, with an extra phase `χ` -/
def psi (θ χ : (V → Bool) → ℝ) (x : V → Bool) : ℂ := Complex.exp (Complex.I * ((θ x + χ x : ℝ) : ℂ)) * ((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ)
lemma card_cfg : (∑ _x : V → Bool, (1 : ℝ)) = 2 ^ Fintype.card V := by simp
lemma psi_star_mul (θ χ χ' : (V → Bool) → ℝ) (x y) : star (psi θ χ x) * psi θ χ' y
    = Complex.exp (Complex.I * ((θ y + χ' y - (θ x + χ x) : ℝ) : ℂ)) / 2 ^ Fintype.card V := by
  have h : (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) = (2 ^ Fintype.card V : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have h2 : Complex.exp (Complex.I * ((θ y + χ' y - (θ x + χ x) : ℝ) : ℂ))
      = Complex.exp (-(Complex.I * ((θ x + χ x : ℝ) : ℂ))) * Complex.exp (Complex.I * ((θ y + χ' y : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2, div_eq_mul_inv, ← h]
  simp only [psi, star_mul', RCLike.star_def, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul]
  ring
lemma nsq_psi (θ χ : (V → Bool) → ℝ) : nsq (psi θ χ) = 1 := by
  have : ∀ x, ‖psi θ χ x‖ ^ 2 = (2 ^ Fintype.card V)⁻¹ := fun x => by
    rw [psi, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity)]
  simp only [nsq, this]; simp
lemma ev_eq_qf (θ : (V → Bool) → ℝ) (A : Op V) : ev (cD θ A) = qf (psi θ 0) A (psi θ 0) := by
  simp only [ev, qf, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_right_comm, psi_star_mul, cD_apply]; simp; ring
lemma norm_ev (A : Op V) : ‖ev A‖ ≤ ‖A‖ := by
  have h : cD (fun _ => 0) A = A := cD_of_zero _ _ fun _ _ _ => rfl
  have := qf_norm (psi (fun _ => 0) 0) (psi (fun _ => 0) 0) A
  rw [← ev_eq_qf, h, nsq_psi] at this; simpa using this
lemma ev_add (A B : Op V) : ev (A + B) = ev A + ev B := by simp [ev, Finset.sum_add_distrib, add_div]
lemma ev_smul (c : ℂ) (A : Op V) : ev (c • A) = c * ev A := by simp [ev, ← Finset.mul_sum, mul_div_assoc]

/-! ### Sums over the bits of neighbours -/
def flipE (a : V) : (V → Bool) ≃ (V → Bool) := ⟨flip a, flip a, flip_flip a, flip_flip a⟩
lemma sum_flip (a : V) (f : (V → Bool) → ℂ) : ∑ x, f (flip a x) = ∑ x, f x := Equiv.sum_comp (flipE a) f
lemma exp_sg (t : ℝ) (a b : Bool) : Complex.exp (Complex.I * ((t * (sg a * sg b) : ℝ) : ℂ))
    = Real.cos t + Complex.I * Real.sin t * (sg a * sg b) := by
  have h : sg a * sg b = 1 ∨ sg a * sg b = -1 := by cases a <;> cases b <;> simp [sg]
  have h' : (sg a : ℂ) * sg b = ((sg a * sg b : ℝ) : ℂ) := by push_cast; rfl
  rw [h']
  rcases h with h | h <;> rw [h, mul_comm Complex.I, Complex.exp_mul_I] <;> simp <;> ring
lemma lsum_flip {t : V → ℝ} {w a : V} {N : Finset V} (ha : a ∉ N) (hw : a ≠ w) (x) : lsum t w N (flip a x) = lsum t w N x := by
  refine Finset.sum_congr rfl fun b hb => ?_
  have hba : b ≠ a := by rintro rfl; exact ha hb
  rw [flip_ne hba, flip_ne hw.symm]

/-- if `R` acts as the identity on `a`, the neighbour `a` contributes the factor `cos` (step 4 of the proof of Theorem 8) -/
lemma peel (R : Op V) (t : V → ℝ) (w a : V) (N : Finset V) (ha : a ∉ N) (hw : a ≠ w) (hR : cX a R = R) :
    ∑ x, ∑ y, R x y * Complex.exp (Complex.I * lsum t w (insert a N) y)
      = Real.cos (t a) * ∑ x, ∑ y, R x y * Complex.exp (Complex.I * lsum t w N y) := by
  have hz : ∑ x, ∑ y, R x y * ((sg (y a) * sg (y w) : ℂ) * Complex.exp (Complex.I * lsum t w N y)) = 0 := by
    set G := ∑ x, ∑ y, R x y * ((sg (y a) * sg (y w) : ℂ) * Complex.exp (Complex.I * lsum t w N y)) with hG
    have : G = -G := by
      nth_rw 1 [hG]
      rw [← sum_flip a, hG, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← sum_flip a, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : R (flip a x) (flip a y) = R x y := congrFun (congrFun hR x) y
      rw [this, lsum_flip ha hw, flip_self, flip_ne hw.symm, sg_not]; push_cast; ring
    have h2 : (2 : ℂ) * G = 0 := by linear_combination this
    simpa using h2
  have e : ∀ y, Complex.exp (Complex.I * lsum t w (insert a N) y) = Real.cos (t a) * Complex.exp (Complex.I * lsum t w N y)
      + Complex.I * Real.sin (t a) * ((sg (y a) * sg (y w) : ℂ) * Complex.exp (Complex.I * lsum t w N y)) := by
    intro y
    have : lsum t w (insert a N) y = t a * (sg (y a) * sg (y w)) + lsum t w N y := by rw [lsum, Finset.sum_insert ha]; rfl
    rw [this, Complex.ofReal_add, mul_add, Complex.exp_add, exp_sg]; ring
  have e2 : ∀ x y, R x y * Complex.exp (Complex.I * lsum t w (insert a N) y) = Real.cos (t a) * (R x y * Complex.exp (Complex.I * lsum t w N y))
      + Complex.I * Real.sin (t a) * (R x y * ((sg (y a) * sg (y w) : ℂ) * Complex.exp (Complex.I * lsum t w N y))) := fun x y => by rw [e]; ring
  simp only [e2, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero]
lemma peel_all (R : Op V) (t : V → ℝ) (w : V) (N M : Finset V) (hNM : Disjoint M N) (hw : w ∉ M) (hR : ∀ a ∈ M, cX a R = R) :
    ∑ x, ∑ y, R x y * Complex.exp (Complex.I * lsum t w (M ∪ N) y)
      = (∏ a ∈ M, Real.cos (t a) : ℝ) * ∑ x, ∑ y, R x y * Complex.exp (Complex.I * lsum t w N y) := by
  induction M using Finset.induction_on with
  | empty => simp
  | insert a M ha ih =>
    rw [disjoint_insert_left] at hNM
    rw [insert_union, peel R t w a (M ∪ N) (by simp [ha, hNM.1]) (fun h => hw (h ▸ mem_insert_self _ _)) (hR a (mem_insert_self _ _)),
      ih hNM.2 (fun h => hw (mem_insert_of_mem h)) (fun b hb => hR b (mem_insert_of_mem hb)), Finset.prod_insert ha]
    push_cast; ring
/-- average of the relative phase: a product of cosines -/
lemma ov_psi (θ : (V → Bool) → ℝ) (t : V → ℝ) (w : V) (N : Finset V) (hw : w ∉ N) :
    ov (psi θ 0) (psi θ (lsum t w N)) = ∏ a ∈ N, Real.cos (t a) := by
  have h := peel_all (1 : Op V) t w ∅ N (by simp) hw (fun a _ => by ext x y; simp [cX, Matrix.one_apply, flip_inj])
  simp only [union_empty] at h
  have e : ∀ f : (V → Bool) → ℂ, ∑ x, ∑ y, (1 : Op V) x y * f y = ∑ x, f x := fun f => by simp [Matrix.one_apply]
  rw [e, e] at h
  have h2 : (∑ x, star (psi θ 0 x) * psi θ (lsum t w N) x) = ((∏ a ∈ N, Real.cos (t a) : ℝ) : ℂ) := by
    have : ∀ x, star (psi θ 0 x) * psi θ (lsum t w N) x = Complex.exp (Complex.I * lsum t w N x) / 2 ^ Fintype.card V := fun x => by
      rw [psi_star_mul]; congr 3; simp
    simp only [this, ← Finset.sum_div]
    rw [h]; simp [lsum]
  rw [ov, ← Complex.re_sum, h2, Complex.ofReal_re]

/-! ### The circuit -/
/-- `B_k`: the observable before mixer `k` and before the measurement of the nodes `T k`
(between cost layer `k` and mixer `k`), from the observable `A_k` after mixer `k` -/
def bk (β : ℕ → ℝ) (T : ℕ → Finset V) (k : ℕ) (A : Op V) : Op V := deph (T k) (cM (β k) A)
/-- `A_{k-1}` from `A_k` -/
def step (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (T : ℕ → Finset V) (k : ℕ) (A : Op V) : Op V := cD (phase (W k)) (bk β T k A)
/-- expectation of `A` after `k` layers, started in `|+…+⟩` -/
def phi (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (T : ℕ → Finset V) : ℕ → Op V → ℂ
  | 0, A => ev A
  | k + 1, A => phi W β T k (step W β T (k + 1) A)
/-- `obs i` is the observable `A_{p-i}`, pulled back through the last `i` layers -/
def obs (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (T : ℕ → Finset V) (p : ℕ) (P : Op V) : ℕ → Op V
  | 0 => P
  | i + 1 => step W β T (p - i) (obs W β T p P i)

variable {W : ℕ → V → V → ℝ} {β : ℕ → ℝ} {T : ℕ → Finset V} {p : ℕ} {P : Op V}

lemma norm_step (k : ℕ) (A : Op V) : ‖step W β T k A‖ ≤ ‖A‖ := (norm_cD _ _).trans ((norm_deph _ _).trans (norm_cM _ _))
lemma norm_phi (k : ℕ) (A : Op V) : ‖phi W β T k A‖ ≤ ‖A‖ := by
  induction k generalizing A with
  | zero => exact norm_ev A
  | succ k ih => exact (ih _).trans (norm_step _ _)
lemma norm_obs (i : ℕ) : ‖obs W β T p P i‖ ≤ ‖P‖ := by
  induction i with
  | zero => exact le_refl _
  | succ i ih => exact (norm_step _ _).trans ih
lemma deph_add (S : Finset V) (A B : Op V) : deph S (A + B) = deph S A + deph S B := by
  ext x y; simp only [deph, Matrix.add_apply]; split <;> simp
lemma deph_smul (S : Finset V) (c : ℂ) (A : Op V) : deph S (c • A) = c • deph S A := by
  ext x y; simp only [deph, Matrix.smul_apply]; split <;> simp
lemma deph_sub (S : Finset V) (A B : Op V) : deph S (A - B) = deph S A - deph S B := by
  ext x y; simp only [deph, Matrix.sub_apply]; split <;> simp
lemma cM_add (b : ℝ) (A B : Op V) : cM b (A + B) = cM b A + cM b B := by simp [cM, mul_add, add_mul]
lemma cM_smul (b : ℝ) (c : ℂ) (A : Op V) : cM b (c • A) = c • cM b A := by simp [cM]
lemma step_add (k : ℕ) (A B : Op V) : step W β T k (A + B) = step W β T k A + step W β T k B := by
  simp only [step, bk, cM_add, deph_add, cD_add]
lemma step_smul (k : ℕ) (c : ℂ) (A : Op V) : step W β T k (c • A) = c • step W β T k A := by
  simp only [step, bk, cM_smul, deph_smul, cD_smul]
lemma phi_add (k : ℕ) (A B : Op V) : phi W β T k (A + B) = phi W β T k A + phi W β T k B := by
  induction k generalizing A B with
  | zero => exact ev_add A B
  | succ k ih => rw [phi, step_add, ih]; rfl
lemma phi_smul (k : ℕ) (c : ℂ) (A : Op V) : phi W β T k (c • A) = c * phi W β T k A := by
  induction k generalizing A with
  | zero => exact ev_smul c A
  | succ k ih => rw [phi, step_smul, ih]; rfl
lemma phi_sub (k : ℕ) (A B : Op V) : phi W β T k (A - B) = phi W β T k A - phi W β T k B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ B, phi_add, phi_smul]; ring
lemma phi_obs (i : ℕ) (hi : i ≤ p) : phi W β T (p - i) (obs W β T p P i) = phi W β T p P := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih (by omega), obs]
    obtain ⟨j, hj⟩ : ∃ j, p - i = j + 1 := ⟨p - i - 1, by omega⟩
    rw [hj, show p - (i + 1) = j by omega]; rfl
lemma phi_one (k : ℕ) : phi W β T k (1 : Op V) = 1 := by
  have h : ∀ k, step W β T k (1 : Op V) = 1 := fun k => by
    have : deph (T k) (1 : Op V) = 1 := by
      ext x y; by_cases e : x = y
      · subst e; simp [deph]
      · simp [deph, Matrix.one_apply, e]
    rw [step, bk, cM, mul_one, mixer_star_mul, this, cD, mul_one, cost_star_mul]
  induction k with
  | zero => simp [phi, ev, Matrix.one_apply]
  | succ k ih => rw [phi, h, ih]
lemma phi_congr {T' : ℕ → Finset V} (k : ℕ) (h : ∀ j, 1 ≤ j → j ≤ k → T j = T' j) (A : Op V) : phi W β T k A = phi W β T' k A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    rw [phi, phi, ih fun j h1 h2 => h j h1 (by omega)]
    simp only [step, bk, h (k + 1) (by omega) le_rfl]
lemma obs_congr {T' : ℕ → Finset V} (i : ℕ) (h : ∀ j, j > p - i → T j = T' j) (hi : i ≤ p) : obs W β T p P i = obs W β T' p P i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [obs, obs, ih (fun j hj => h j (by omega)) (by omega)]
    simp only [step, bk, h (p - i) (by omega)]

/-! ### Light cone -/
/-- nodes within distance `r` of the edge `{u, v}` -/
def ball (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) : ℕ → Finset V
  | 0 => {u, v}
  | r + 1 => ball Adj u v r ∪ univ.filter fun a => ∃ b ∈ ball Adj u v r, Adj a b
variable {Adj : V → V → Prop} [DecidableRel Adj] {u v : V}
lemma ball_mono {r s : ℕ} (h : r ≤ s) : ball Adj u v r ⊆ ball Adj u v s := by
  induction s, h using Nat.le_induction with
  | base => exact Subset.refl _
  | succ s _ ih => exact ih.trans subset_union_left

/-- the paper's Lemma 1 -/
theorem support (hs : ∀ k a b, W k a b = W k b a) (h0 : ∀ k a, W k a a = 0) (hA : ∀ k a b, W k a b ≠ 0 → Adj a b)
    (hP : ∀ a, a ∉ ball Adj u v 0 → Triv a P) (i : ℕ) : ∀ a, a ∉ ball Adj u v i → Triv a (obs W β T p P i) := by
  induction i with
  | zero => exact hP
  | succ i ih =>
    intro a ha
    simp only [ball, mem_union, mem_filter, mem_univ, true_and, not_or, not_exists, not_and] at ha
    refine triv_cD _ (hs _) (h0 _) (triv_deph (triv_cM (ih a ha.1) _) _) fun b hb => ?_
    have hb' : b ∉ ball Adj u v i := fun h => ha.2 b h (hA _ _ _ hb)
    exact (triv_deph (triv_cM (ih b hb') _) _).1

/-! ### Bookkeeping lemmas -/
lemma off_deph {w : V} {S : Finset V} (A : Op V) : off w (deph S A) = deph S (off w A) := by
  ext x y; simp only [off, deph]; split <;> simp
lemma deph_comm1 (w : V) (S : Finset V) (A : Op V) : deph {w} (deph S A) = deph S (deph {w} A) := by
  ext x y; simp only [deph, mem_singleton, forall_eq]; by_cases h : x w = y w <;> simp [h]
lemma dz_deph {w : V} {S : Finset V} (A : Op V) : dz w (deph S A) = deph S (dz w A) := by
  rw [dz_eq, dz_eq, deph_comm1, cX_deph, deph_smul, deph_sub]
lemma deph_mem {w : V} {S : Finset V} (h : w ∈ S) (A : Op V) : deph S A = deph S (deph {w} A) := by
  ext x y; simp only [deph, mem_singleton, forall_eq]
  by_cases e : ∀ a ∈ S, x a = y a
  · simp [e, e w h]
  · simp [e]
lemma split_off (w : V) (A : Op V) : A = deph {w} A + off w A := by
  ext x y; by_cases h : x w = y w <;> simp [deph, off, h]
/-- `Z_w ⊗ q` -/
def IsZ (w : V) (Q : Op V) : Prop := deph {w} Q = Q ∧ cX w Q = -Q
lemma isZ_dz (w : V) (A : Op V) : IsZ w (dz w A) := by
  constructor
  · ext x y; by_cases h : x w = y w <;> simp [deph, dz, h]
  · ext x y; by_cases h : x w = y w <;> simp [cX, dz, h]; ring
lemma isZ_oz (w : V) (A : Op V) : IsZ w (oz w A) := by
  constructor
  · ext x y
    simp only [oz, deph, Matrix.smul_apply, Matrix.sub_apply, mul_Xo, Xo_mul, mem_singleton, forall_eq]
    have h' : ¬ x w = y w → x w = !y w := by cases x w <;> cases y w <;> simp
    by_cases h : x w = y w <;> simp [off, h]
    rw [h' h]; simp
  · ext x y
    simp only [oz, cX, Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, mul_Xo, Xo_mul, flip_flip, smul_eq_mul]; ring
lemma isZ_deph {w : V} {Q : Op V} (h : IsZ w Q) (S : Finset V) : IsZ w (deph S Q) := by
  refine ⟨by rw [deph_comm1, h.1], ?_⟩
  rw [cX_deph, h.2, ← neg_one_smul ℂ, deph_smul, neg_one_smul]
lemma isZ_smul {w : V} {Q : Op V} (h : IsZ w Q) (c : ℂ) : IsZ w (c • Q) := by
  refine ⟨by rw [deph_smul, h.1], ?_⟩
  ext x y; have := congrFun (congrFun h.2 x) y; simp only [cX, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at *; rw [this]; ring
lemma eI_cM' (w : V) (b : ℝ) (A : Op V) : eI w (cM' w b A) = cM' w b (eI w A) := by
  rw [eI, eI, deph1_cM', cX_cM', cM'_smul, cM'_add]
/-- dephasing after the mixer, for `w` -/
lemma deph_cM (w : V) (b : ℝ) (A : Op V) : deph {w} (cM b A)
    = cM' w b (eI w A) + (Real.cos (2*b) : ℂ) • dz w (cM' w b A) + (Complex.I * Real.sin (2*b)) • oz w (cM' w b A) := by
  rw [cM_split w, deph1_split, eI_cm1, dz_cm1, eI_cM']; abel
lemma norm_cos_smul (b : ℝ) (A : Op V) : ‖(Real.cos (2*b) : ℂ) • A‖ = |Real.cos (2*b)| * ‖A‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
lemma norm_sin_smul (b : ℝ) (A : Op V) : ‖(Complex.I * Real.sin (2*b)) • A‖ = |Real.sin (2*b)| * ‖A‖ := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-! ### The constants of the paper -/
/-- nodes whose links to `w` matter in cost layer `k` -/
def Nk (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p m k : ℕ) : Finset V := if k ≤ m then univ else ball Adj u v (p - m - 1)
/-- `κ_k = sin(min(π/2, ∑ dist(J_{wa} γ_k, π ℤ)))`; nodes that are not neighbours have weight 0 and do not contribute -/
def kap (W : ℕ → V → V → ℝ) (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p m : ℕ) (w : V) (k : ℕ) : ℝ :=
  arc (∑ a ∈ Nk Adj u v p m k, near Real.pi (W k w a))
def S (β : ℕ → ℝ) (k : ℕ) : ℝ := |Real.sin (2 * β k)|
def C (β : ℕ → ℝ) (k : ℕ) : ℝ := |Real.cos (2 * β k)|
/-- private shell neighbours of `w` -/
def priv (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p : ℕ) (w : V) : Finset V :=
  univ.filter fun a => Adj w a ∧ a ∉ ball Adj u v (p - 1) ∧ ∀ b, Adj a b → b ∈ ball Adj u v (p - 1) → b = w
/-- `τ_1` -/
def tau1 (W : ℕ → V → V → ℝ) (w : V) (M : Finset V) : ℝ :=
  (∏ a ∈ M, |Real.cos (W 1 w a)|) * Real.sqrt (1 - ∏ a ∈ univ \ M, Real.cos (W 1 w a) ^ 2)
/-- the sequences `ζ`, `ω`, `τ` of Eq. (8) and below for a node `w` at distance `r = p - m` -/
structure Consts (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p m : ℕ) (w : V)
    (ζ ω τ : ℕ → ℝ) : Prop where
  z0 : ζ (m+1) = 0
  o1 : ω (m+1) = 0
  o2 : ω (m+2) = 0
  z : ∀ k, 1 ≤ k → k ≤ m → ζ k = min (1/2) (kap W Adj u v p m w (k+1) / 2 + C β (k+1) * ζ (k+1) + S β (k+1) * ω (k+2))
  o : ∀ k, 1 ≤ k → k ≤ m → ω k = min (1/2) (ω (k+1) + S β k * ζ k)
  t1 : τ 1 = tau1 W w (priv Adj u v p w)
  t : ∀ k, 1 ≤ k → k < m → τ (k+1) = min 1 (C β k * τ k + kap W Adj u v p m w (k+1))
/-- `ε_w` of Eq. (9) -/
def eps (β : ℕ → ℝ) (m : ℕ) (ζ ω τ : ℕ → ℝ) : ℝ :=
  min (1/2) (ω 2 + S β 1 * τ 1 * ζ 1) + ∑ k ∈ Icc 2 m, S β (k-1) * τ (k-1) * ω k

/-! ### Step 2 of the proof of Theorem 14: the observable -/
lemma near_nonneg (t x : ℝ) : 0 ≤ near t x := abs_nonneg _
lemma arc_bound (t : V → ℝ) (w : V) (N : Finset V) (A : Op V) : ‖A - cD (lsum t w N) A‖ ≤ 2 * ‖A‖ * arc (∑ b ∈ N, near Real.pi (t b)) := by
  obtain ⟨z, hz, ψ, h1, h2⟩ := lsum_arc t w N
  exact arc_lemma _ ψ z _ hz h1 h2 A
lemma kap_nonneg (m : ℕ) (w : V) (k : ℕ) : 0 ≤ kap W Adj u v p m w k := arc_nonneg (Finset.sum_nonneg fun _ _ => near_nonneg _ _)

section obsSide
variable {w : V} {m : ℕ} {ζ ω τ : ℕ → ℝ}

/-- commutator with the links of `w` in layer `k`; in layer `m+1` only the links into `L_{r-1}` count -/
lemma kap_bound (hs : ∀ k a b, W k a b = W k b a) (h0 : ∀ k a, W k a a = 0) (k : ℕ) (b : Op V) (hb : ‖b‖ ≤ 1/2)
    (hloc : ¬ k ≤ m → ∀ a, a ∉ ball Adj u v (p - m - 1) → ∀ x y, x a ≠ y a → b x y = 0) (hw : w ∉ ball Adj u v (p - m - 1)) :
    ‖b - cD (dph (W k) w) b‖ ≤ kap W Adj u v p m w k := by
  have e : cD (dph (W k) w) b = cD (lsum (W k w) w (Nk Adj u v p m k)) b := by
    ext x y; rw [cD_apply, cD_apply, dph_eq _ (hs k) (h0 k), dph_eq _ (hs k) (h0 k)]
    by_cases hk : k ≤ m
    · simp [Nk, hk]
    · by_cases hz : b x y = 0
      · simp [hz]
      · have hxy : ∀ a, a ∉ ball Adj u v (p - m - 1) → x a = y a := fun a ha => by
          by_contra h; exact hz (hloc hk a ha x y h)
        have hs' : ∀ z, lsum (W k w) w univ z = lsum (W k w) w (ball Adj u v (p - m - 1)) z + lsum (W k w) w (univ \ ball Adj u v (p - m - 1)) z := fun z => by
          simp only [lsum]; rw [add_comm, Finset.sum_sdiff (subset_univ _)]
        have h2 : lsum (W k w) w (univ \ ball Adj u v (p - m - 1)) x = lsum (W k w) w (univ \ ball Adj u v (p - m - 1)) y := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [hxy a (mem_sdiff.mp ha).2, hxy w hw]
        congr 2; rw [hs', hs', h2]; simp only [Nk, hk, ite_false]; push_cast; ring
  rw [e]
  refine (arc_bound _ _ _ _).trans ?_
  have := kap_nonneg (W := W) (Adj := Adj) (u := u) (v := v) (p := p) m w k
  rw [kap] at this ⊢
  nlinarith

/-- from `B_{k}` to `A_{k-1}` -/
lemma back_cost (hs : ∀ k a b, W k a b = W k b a) (h0 : ∀ k a, W k a a = 0) (k : ℕ) (A : Op V) (hA : ‖A‖ ≤ 1/2)
    (hloc : ¬ k ≤ m → ∀ a, a ∉ ball Adj u v (p - m - 1) → ∀ x y, x a ≠ y a → bk β T k A x y = 0) (hw : w ∉ ball Adj u v (p - m - 1)) :
    ‖off w (step W β T k A)‖ ≤ ‖off w (bk β T k A)‖ ∧
    ‖dz w (step W β T k A)‖ ≤ min (1/2) (kap W Adj u v p m w k / 2 + ‖dz w (bk β T k A)‖) := by
  have hB : ‖bk β T k A‖ ≤ 1/2 := ((norm_deph _ _).trans (norm_cM _ _)).trans hA
  refine ⟨by rw [step, off_cD]; exact norm_cD _ _, le_min ((norm_dz _ _).trans ((norm_step _ _).trans hA)) ?_⟩
  refine dz_cD_norm _ _ _ _ (kap_bound hs h0 k _ ((norm_deph1 _ _).trans hB) (fun hk a ha x y e => ?_) hw)
  simp only [deph]; split
  · exact hloc hk a ha x y e
  · rfl
/-- from `A_k` to `B_k` -/
lemma back_mixer (k : ℕ) (A : Op V) (hA : ‖A‖ ≤ 1/2) :
    ‖off w (bk β T k A)‖ ≤ min (1/2) (‖off w A‖ + S β k * ‖dz w A‖) ∧
    ‖dz w (bk β T k A)‖ ≤ C β k * ‖dz w A‖ + S β k * ‖off w A‖ := by
  have hB : ‖bk β T k A‖ ≤ 1/2 := ((norm_deph _ _).trans (norm_cM _ _)).trans hA
  refine ⟨le_min ((norm_off _ _).trans hB) ?_, ?_⟩
  · rw [bk, off_deph, cM_split w, off_cm1]
    refine (norm_deph _ _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · refine (norm_oo _ _ _).trans ?_; rw [off_cM']; exact norm_cM' _ _ _
    · rw [neg_smul, norm_neg, norm_sin_smul]
      refine mul_le_mul_of_nonneg_left ((norm_mul_Xo _ _).trans ?_) (abs_nonneg _)
      rw [dz_cM']; exact norm_cM' _ _ _
  · rw [bk, dz_deph, cM_split w, dz_cm1]
    refine (norm_deph _ _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_cos_smul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [dz_cM']; exact norm_cM' _ _ _
    · rw [norm_sin_smul]
      refine mul_le_mul_of_nonneg_left ((norm_oz _ _).trans ?_) (abs_nonneg _)
      rw [off_cM']; exact norm_cM' _ _ _

/-- the paper's Eq. (12) -/
lemma obs_bounds (hs : ∀ k a b, W k a b = W k b a) (h0 : ∀ k a, W k a a = 0) (hAd : ∀ k a b, W k a b ≠ 0 → Adj a b)
    (hP : ∀ a, a ∉ ball Adj u v 0 → Triv a P) (hP1 : ‖P‖ ≤ 1/2) (hm : m + 1 ≤ p) (hw : w ∉ ball Adj u v (p - m - 1))
    (hc : Consts W β Adj u v p m w ζ ω τ) (j : ℕ) : ∀ k, 1 ≤ k → k + j = m →
    ‖off w (obs W β T p P (p - k))‖ ≤ ω (k+1) ∧ ‖dz w (obs W β T p P (p - k))‖ ≤ ζ k ∧
    ‖off w (bk β T k (obs W β T p P (p - k)))‖ ≤ ω k := by
  have hn : ∀ i, ‖obs W β T p P i‖ ≤ 1/2 := fun i => (norm_obs i).trans hP1
  have hstep : ∀ k, 1 ≤ k → k ≤ m → obs W β T p P (p - k) = step W β T (k+1) (obs W β T p P (p - (k+1))) := fun k h1 h2 => by
    obtain ⟨i, hi⟩ : ∃ i, p - k = i + 1 := ⟨p - k - 1, by omega⟩
    rw [hi, obs, show p - i = k + 1 by omega, show p - (k+1) = i by omega]
  have hS : ∀ k, 0 ≤ S β k := fun k => abs_nonneg _
  have hC : ∀ k, 0 ≤ C β k := fun k => abs_nonneg _
  -- `A_k` bounds give the `B_k` bound
  have hB : ∀ k, 1 ≤ k → k ≤ m → ‖off w (obs W β T p P (p - k))‖ ≤ ω (k+1) → ‖dz w (obs W β T p P (p - k))‖ ≤ ζ k →
      ‖off w (bk β T k (obs W β T p P (p - k)))‖ ≤ ω k := fun k h1 h2 a b => by
    rw [hc.o k h1 h2]
    exact (back_mixer k _ (hn _)).1.trans (min_le_min_left _ (add_le_add a (mul_le_mul_of_nonneg_left b (hS k))))
  induction j with
  | zero =>
    intro k h1 h2
    obtain rfl : k = m := by omega
    have hT : ∀ a, a ∉ ball Adj u v (p - k - 1) → Triv a (bk β T (k+1) (obs W β T p P (p - (k+1)))) := fun a ha =>
      triv_deph (triv_cM (support hs h0 hAd hP _ a (by rwa [show p - (k+1) = p - k - 1 by omega])) _) _
    obtain ⟨a1, a2⟩ := back_cost (β := β) (T := T) hs h0 (k+1) (obs W β T p P (p - (k+1))) (hn _) (fun _ a ha => (hT a ha).1) hw
    rw [← hstep k h1 le_rfl, triv_off (hT w hw), norm_zero] at a1
    rw [← hstep k h1 le_rfl, triv_dz (hT w hw), norm_zero] at a2
    have b1 : ‖off w (obs W β T p P (p - k))‖ ≤ ω (k+1) := by rw [hc.o1]; exact a1
    have b2 : ‖dz w (obs W β T p P (p - k))‖ ≤ ζ k := by
      rw [hc.z k h1 le_rfl, hc.z0, hc.o2]; simpa using a2
    exact ⟨b1, b2, hB k h1 le_rfl b1 b2⟩
  | succ j ih =>
    intro k h1 h2
    obtain ⟨c1, c2, c3⟩ := ih (k+1) (by omega) (by omega)
    obtain ⟨a1, a2⟩ := back_cost (m := m) (β := β) (T := T) hs h0 (k+1) (obs W β T p P (p - (k+1))) (hn _) (fun h => absurd (by omega) h) hw
    rw [← hstep k h1 (by omega)] at a1 a2
    have b1 := a1.trans c3
    have b2 : ‖dz w (obs W β T p P (p - k))‖ ≤ ζ k := by
      rw [hc.z k h1 (by omega)]
      refine a2.trans (min_le_min_left _ ?_)
      have := (back_mixer (β := β) (T := T) (w := w) (k+1) (obs W β T p P (p - (k+1))) (hn _)).2
      have d1 := mul_le_mul_of_nonneg_left c2 (hC (k+1))
      have d2 := mul_le_mul_of_nonneg_left c1 (hS (k+1))
      rw [add_assoc]; exact add_le_add_right (this.trans (add_le_add d1 d2)) _
    exact ⟨b1, b2, hB k h1 (by omega) b1 b2⟩
end obsSide

/-! ### Steps 3 to 5: the state -/
lemma star_cD (θ : (V → Bool) → ℝ) (A : Op V) : star (cD θ A) = cD θ (star A) := by simp [cD, star_mul, mul_assoc]
lemma star_deph (R : Finset V) (A : Op V) : star (deph R A) = deph R (star A) := by
  ext x y; simp only [Matrix.star_apply, deph]
  have : (∀ a ∈ R, y a = x a) ↔ ∀ a ∈ R, x a = y a := forall₂_congr fun _ _ => eq_comm
  simp only [this]; split <;> simp
lemma star_cM (b : ℝ) (A : Op V) : star (cM b A) = cM b (star A) := by simp [cM, star_mul, mul_assoc]
lemma star_cM' (w : V) (b : ℝ) (A : Op V) : star (cM' w b A) = cM' w b (star A) := by simp [cM', star_mul, mul_assoc]
lemma star_dz (w : V) (A : Op V) : star (dz w A) = dz w (star A) := by
  ext x y; simp only [Matrix.star_apply, dz, eq_comm (a := y w)]; split <;> simp
lemma star_obs (hP : star P = P) (i : ℕ) : star (obs W β T p P i) = obs W β T p P i := by
  induction i with
  | zero => exact hP
  | succ i ih => rw [obs, step, bk, star_cD, star_deph, star_cM, ih]

lemma cM'_eq (w : V) (b : ℝ) (A : Op V) : cM' w b A = cm1 w (-b) (cM b A) := by
  obtain ⟨_, _, h⟩ := dbl b
  rw [cM_split w]; generalize cM' w b A = B
  ext x y
  simp only [cm1, flip_flip, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  have h' : ((Real.cos b : ℂ)^2 + (Real.sin b : ℂ)^2)^2 = 1 := by rw [h]; norm_num
  linear_combination (-(B x y)) * h' + (2 * (Real.cos b : ℂ)^2 * (Real.sin b : ℂ)^2 * (B x y - B (flip w x) (flip w y))) * Complex.I_sq
lemma triv_cM' {a w : V} (haw : a ≠ w) {A : Op V} (h : Triv a A) (b : ℝ) : Triv a (cM' w b A) := by
  rw [cM'_eq]
  have h1 := triv_cM h b
  generalize cM b A = B at h1 ⊢
  have hf : ∀ x, flip w (flip a x) = flip a (flip w x) := fun x => by
    ext c; by_cases h1 : c = a <;> by_cases h2 : c = w <;> simp_all [flip, Function.update]
  have e : ∀ x y, B (flip a x) (flip a y) = B x y := fun x y => congrFun (congrFun h1.2 x) y
  constructor
  · intro x y hxy
    have g : ∀ x' y', x' a ≠ y' a → B x' y' = 0 := h1.1
    simp only [cm1]
    rw [g x y hxy, g (flip w x) (flip w y) (by rwa [flip_ne haw, flip_ne haw]), g (flip w x) y (by rwa [flip_ne haw]), g x (flip w y) (by rwa [flip_ne haw])]
    simp
  · ext x y; simp only [cX, cm1, hf, e]
lemma triv_dz' {a w : V} (haw : a ≠ w) {A : Op V} (h : Triv a A) : Triv a (dz w A) := by
  have hf : ∀ x, flip w (flip a x) = flip a (flip w x) := fun x => by
    ext c; by_cases h1 : c = a <;> by_cases h2 : c = w <;> simp_all [flip, Function.update]
  have e : ∀ x y, A (flip a x) (flip a y) = A x y := fun x y => congrFun (congrFun h.2 x) y
  constructor
  · intro x y hxy
    simp only [dz]; rw [h.1 x y hxy, h.1 _ _ (by rwa [flip_ne haw, flip_ne haw])]; simp
  · ext x y; simp only [cX, dz, hf, e, flip_ne haw.symm]

/-- the interference term of the first layer: steps 3 and 4 of the proof of Theorem 8 -/
lemma first_layer {w : V} (Q : Op V) (hQ : IsZ w Q) (hsa : star Q = Q) (hs : ∀ k a b, W k a b = W k b a) (h0 : ∀ k a, W k a a = 0)
    (M : Finset V) (hwM : w ∉ M) (hM : ∀ a ∈ M, Triv a Q ∧ ∀ b, W 1 a b ≠ 0 → b = w ∨ Triv b Q) :
    ‖ev (cD (phase (W 1)) (Q * Xo w))‖ ≤ ‖Q‖ * tau1 W w M := by
  set θ := phase (W 1)
  set t := W 1 w
  have hzero : ∀ x y, x w ≠ y w → Q x y = 0 := fun x y h => by
    rw [← hQ.1]; simp [deph, h]
  have hflip : ∀ x y, Q (flip w x) (flip w y) = - Q x y := fun x y => congrFun (congrFun hQ.2 x) y
  -- the matrix element with all neighbours
  have e1 : ev (cD θ (Q * Xo w)) = (∑ x, ∑ y, cD θ Q x y * Complex.exp (Complex.I * lsum t w univ y)) / 2 ^ Fintype.card V := by
    rw [ev]; congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_flip w]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [cD_apply, cD_apply, mul_Xo, flip_flip, ← dph_eq _ (hs 1) (h0 1), dph, mul_right_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hR : ∀ a ∈ M, cX a (cD θ Q) = cD θ Q := fun a ha => by
    refine (triv_cD (W 1) (hs 1) (h0 1) (hM a ha).1 fun b hb x y hxy => ?_).2
    rcases (hM a ha).2 b hb with rfl | h
    · exact hzero x y hxy
    · exact h.1 x y hxy
  have hwt : t w = 0 := h0 1 w
  -- remove `w` itself from the sums
  set N := (univ \ M).erase w with hN
  have hl : ∀ y, lsum t w univ y = lsum t w (M ∪ N) y := fun y => by
    rw [lsum, lsum, ← Finset.sum_erase univ (a := w) (by simp [hwt])]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b; simp only [hN, mem_erase, mem_univ, and_true, mem_union, mem_sdiff, true_and]
    constructor
    · intro h; by_cases hb : b ∈ M <;> simp [hb, h]
    · rintro (h | h); exacts [fun e => hwM (e ▸ h), h.1]
  have hd : Disjoint M N := by
    rw [Finset.disjoint_left]; intro a ha hb; simp [hN, ha] at hb
  simp only [hl] at e1
  rw [peel_all (cD θ Q) t w N M hd hwM hR] at e1
  have e2 : (∑ x, ∑ y, cD θ Q x y * Complex.exp (Complex.I * lsum t w N y)) / 2 ^ Fintype.card V = qf (psi θ 0) Q (psi θ (lsum t w N)) := by
    simp only [qf, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_right_comm, psi_star_mul, cD_apply, mul_right_comm, ← Complex.exp_add, div_mul_eq_mul_div]
    congr 4; push_cast; simp; ring
  rw [mul_div_assoc, e2] at e1
  -- the full matrix element is imaginary
  have him : star (ev (cD θ (Q * Xo w))) = - ev (cD θ (Q * Xo w)) := by
    have hq : ∀ x y, star (Q y x) = Q x y := fun x y => by rw [← Matrix.star_apply, hsa]
    simp only [ev, star_div₀, star_sum, star_pow]
    rw [← neg_div]; congr 1
    · rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hX : ∀ a b, (Q * Xo w) a b = Q a (flip w b) := fun a b => mul_Xo w Q a b
      rw [cD_apply, cD_apply, hX, hX, star_mul', hq]
      have h1 : Q (flip w x) y = - Q x (flip w y) := by rw [← hflip, flip_flip]
      have h2 : star (Complex.exp (Complex.I * ((θ x : ℂ) - θ y))) = Complex.exp (Complex.I * ((θ y : ℂ) - θ x)) := by
        rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp; ring
      rw [h1, h2]; ring
    · simp
  set Pr := ∏ a ∈ M, Real.cos (t a)
  set q := qf (psi θ 0) Q (psi θ (lsum t w N))
  have hre : Pr * q.re = 0 := by
    have h1 := congrArg Complex.re him
    rw [RCLike.star_def, Complex.conj_re, Complex.neg_re] at h1
    have h2 := congrArg Complex.re e1
    rw [Complex.re_ofReal_mul] at h2; linarith
  have hT : tau1 W w M = |Pr| * Real.sqrt (1 - (∏ a ∈ N, Real.cos (t a)) ^ 2) := by
    have h1 : ∏ a ∈ univ \ M, Real.cos (t a) ^ 2 = (∏ a ∈ N, Real.cos (t a)) ^ 2 := by
      rw [← Finset.prod_pow, hN, Finset.prod_erase _ (by simp [hwt])]
    rw [tau1, h1, Finset.abs_prod]
  rw [e1, hT, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne Pr 0 with h | h
  · simp [h]
  · have hq0 : q.re = 0 := by simpa [h] using hre
    have := qf_imag (psi θ 0) (psi θ (lsum t w N)) Q hsa (nsq_psi _ _) (nsq_psi _ _) hq0
    rw [ov_psi θ t w N (by simp [hN])] at this
    calc _ ≤ |Pr| * (‖Q‖ * Real.sqrt (1 - (∏ a ∈ N, Real.cos (t a)) ^ 2)) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = _ := by ring

/-- how strongly the state after cost layer 1 depends on the bit of `w` -/
lemma first_tau {w : V} (Q : Op V) (hQ : IsZ w Q) (hs : ∀ k a b, W k a b = W k b a) (h0 : ∀ k a, W k a a = 0) :
    ‖ev (cD (phase (W 1)) Q)‖ ≤ ‖Q‖ * tau1 W w ∅ := by
  set θ := phase (W 1)
  set t := W 1 w
  have hflip : ∀ x y, Q (flip w x) (flip w y) = - Q x y := fun x y => congrFun (congrFun hQ.2 x) y
  have hwt : t w = 0 := h0 1 w
  set N := univ.erase w with hN
  have hl : ∀ y, lsum t w N y = dph (W 1) w y := fun y => by
    rw [dph_eq _ (hs 1) (h0 1), lsum, lsum, Finset.sum_erase _ (by simp [t, hwt])]
  have e : qf (psi θ (lsum t w N)) Q (psi θ (lsum t w N)) = - qf (psi θ 0) Q (psi θ 0) := by
    simp only [qf]
    rw [← sum_flip w, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sum_flip w, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hp : ∀ z, θ (flip w z) + lsum t w N (flip w z) = θ z := fun z => by rw [hl, dph, flip_flip]; ring
    rw [hflip, mul_neg, neg_mul, mul_right_comm, psi_star_mul, hp, hp, mul_right_comm (star _), psi_star_mul]; simp
  have h := qf_diff (psi θ 0) (psi θ (lsum t w N)) Q (nsq_psi _ _) (nsq_psi _ _)
  rw [e, ov_psi θ t w N (by simp [hN]), sub_neg_eq_add, ← two_mul, norm_mul] at h
  have h1 : tau1 W w ∅ = Real.sqrt (1 - (∏ a ∈ N, Real.cos (t a)) ^ 2) := by
    rw [tau1, ← Finset.prod_pow, hN, Finset.prod_erase _ (by simp [hwt])]; simp [t]
  rw [ev_eq_qf, h1]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this] at h; linarith

/-! ### Theorem 14 -/
section main
variable {w : V} {m : ℕ} {ζ ω τ : ℕ → ℝ}

/-- step 3 of the proof of Theorem 14 -/
lemma state_tau (hs : ∀ k a b, W k a b = W k b a) (h0 : ∀ k a, W k a a = 0) (hc : Consts W β Adj u v p m w ζ ω τ)
    (hpr : priv Adj u v p w = ∅) (j : ℕ) : j + 1 ≤ m → (∀ i, 1 ≤ i → i ≤ j → w ∈ T i) → ∀ Q : Op V, IsZ w Q →
    ‖phi W β T j (cD (phase (W (j+1))) Q)‖ ≤ ‖Q‖ * τ (j+1) := by
  induction j with
  | zero => intro _ _ Q hQ; rw [hc.t1, hpr]; exact first_tau Q hQ hs h0
  | succ j ih =>
    intro hj hT Q hQ
    have hk := kap_nonneg (W := W) (Adj := Adj) (u := u) (v := v) (p := p) m w (j+1+1)
    rw [hc.t (j+1) (by omega) (by omega), mul_min_of_nonneg _ _ (norm_nonneg Q), mul_one]
    refine le_min ((norm_phi _ _).trans (norm_cD _ _)) ?_
    set E := cD (phase (W (j+1+1))) Q with hE
    have hdE : deph {w} E = E := by rw [hE, deph_cD, hQ.1]
    have hoE : off w E = 0 := by
      ext x y; have := congrFun (congrFun hdE x) y; simp only [deph, mem_singleton, forall_eq] at this
      by_cases h : x w = y w <;> simp [off, h] at this ⊢; exact this.symm
    have h1 : phi W β T (j+1) E = phi W β T j (cD (phase (W (j+1))) (deph (T (j+1)) (cM' w (β (j+1)) (eI w E))))
        + phi W β T j (cD (phase (W (j+1))) ((Real.cos (2 * β (j+1)) : ℂ) • deph (T (j+1)) (dz w (cM' w (β (j+1)) E)))) := by
      rw [phi, step, bk, deph_mem (hT (j+1) (by omega) le_rfl), deph_cM]
      have : oz w (cM' w (β (j+1)) E) = 0 := by rw [oz, off_cM', hoE]; simp [cM']
      rw [this, smul_zero, add_zero, deph_add, cD_add, phi_add, deph_smul]
    have h2 : ‖eI w E‖ ≤ ‖Q‖ * kap W Adj u v p m w (j+1+1) := by
      refine eI_cD_norm _ _ Q hQ.1 hQ.2 _ ?_
      have e : dph (W (j+1+1)) w = lsum (W (j+1+1) w) w univ := funext fun x => dph_eq _ (hs _) (h0 _) w x
      rw [e, kap, Nk, ite_eq_left hj]; have := arc_bound (W (j+1+1) w) w univ Q; linarith
    have h3 := ih (by omega) (fun i a b => hT i a (by omega)) _ (isZ_smul (isZ_deph (isZ_dz w (cM' w (β (j+1)) E)) (T (j+1))) (Real.cos (2 * β (j+1)) : ℂ))
    have h4 : ‖(Real.cos (2 * β (j+1)) : ℂ) • deph (T (j+1)) (dz w (cM' w (β (j+1)) E))‖ ≤ C β (j+1) * ‖Q‖ := by
      rw [norm_cos_smul]
      exact mul_le_mul_of_nonneg_left ((norm_deph _ _).trans ((norm_dz _ _).trans ((norm_cM' _ _ _).trans (norm_cD _ _)))) (abs_nonneg _)
    have ht : 0 ≤ τ (j+1) := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · rw [hc.t1]; exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)
      · have : ∀ i, i + 1 ≤ m → 0 ≤ τ (i+1) := by
          intro i; induction i with
          | zero => intro _; rw [hc.t1]; exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)
          | succ i hi => intro h'; rw [hc.t (i+1) (by omega) (by omega)]
                         exact le_min zero_le_one (add_nonneg (mul_nonneg (abs_nonneg _) (hi (by omega))) (kap_nonneg _ _ _))
        exact this j (by omega)
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h5 := (norm_phi (W := W) (β := β) (T := T) j (cD (phase (W (j+1))) (deph (T (j+1)) (cM' w (β (j+1)) (eI w E))))).trans
      ((norm_cD _ _).trans ((norm_deph _ _).trans ((norm_cM' _ _ _).trans h2)))
    nlinarith [mul_le_mul_of_nonneg_right h4 ht]

lemma tau_nonneg (hc : Consts W β Adj u v p m w ζ ω τ) (i : ℕ) : i + 1 ≤ m → 0 ≤ τ (i+1) := by
  induction i with
  | zero => intro _; rw [hc.t1]; exact mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)
  | succ i hi => intro h'; rw [hc.t (i+1) (by omega) (by omega)]
                 exact le_min zero_le_one (add_nonneg (mul_nonneg (abs_nonneg _) (hi (by omega))) (kap_nonneg _ _ _))

/-- step 4 of the proof of Theorem 14 -/
lemma state_off (hs : ∀ k a b, W k a b = W k b a) (h0 : ∀ k a, W k a a = 0) (hc : Consts W β Adj u v p m w ζ ω τ)
    (hpr : priv Adj u v p w = ∅) (j : ℕ) (hj : j + 1 ≤ m) (hT : ∀ i, 1 ≤ i → i ≤ j + 1 → w ∈ T i) (Y : Op V) :
    ‖phi W β T (j+1) (cD (phase (W (j+1+1))) (off w Y))‖ ≤ S β (j+1) * τ (j+1) * ‖off w Y‖ := by
  set E := cD (phase (W (j+1+1))) (off w Y) with hE
  have hdO : deph {w} (off w Y) = 0 := by
    ext x y; by_cases h : x w = y w <;> simp [deph, off, h]
  have hdE : deph {w} E = 0 := by rw [hE, deph_cD, hdO]; simp [cD]
  have e1 : eI w E = 0 := by
    rw [eI, hdE]; ext x y; simp [cX]
  have e2 : dz w E = 0 := by rw [dz_eq, hdE]; ext x y; simp [cX]
  have h1 : phi W β T (j+1) E = phi W β T j (cD (phase (W (j+1))) ((Complex.I * Real.sin (2 * β (j+1))) • deph (T (j+1)) (oz w (cM' w (β (j+1)) E)))) := by
    rw [phi, step, bk, deph_mem (hT (j+1) (by omega) le_rfl), deph_cM, e1, dz_cM', e2]
    have : cM' w (β (j+1)) (0 : Op V) = 0 := by simp [cM']
    rw [this, smul_zero, zero_add, zero_add, deph_smul]
  rw [h1]
  refine (state_tau hs h0 hc hpr j hj (fun i a b => hT i a (by omega)) _ (isZ_smul (isZ_deph (isZ_oz w _) _) _)).trans ?_
  have h4 : ‖(Complex.I * Real.sin (2 * β (j+1))) • deph (T (j+1)) (oz w (cM' w (β (j+1)) E))‖ ≤ S β (j+1) * ‖off w Y‖ := by
    rw [norm_sin_smul]
    refine mul_le_mul_of_nonneg_left ((norm_deph _ _).trans ((norm_oz _ _).trans ?_)) (abs_nonneg _)
    rw [off_cM']; exact (norm_cM' _ _ _).trans ((norm_off _ _).trans (norm_cD _ _))
  nlinarith [mul_le_mul_of_nonneg_right h4 (tau_nonneg hc j hj)]

/-- adding one measurement of `w` before mixer `k` (steps 4 and 5) -/
lemma one_measurement (hs : ∀ k a b, W k a b = W k b a) (h0 : ∀ k a, W k a a = 0) (hAd : ∀ k a b, W k a b ≠ 0 → Adj a b)
    (hP : ∀ a, a ∉ ball Adj u v 0 → Triv a P) (hP1 : ‖P‖ ≤ 1/2) (hPs : star P = P) (hm : m + 1 ≤ p)
    (hw : w ∉ ball Adj u v (p - m - 1)) (hw' : w ∈ ball Adj u v (p - m)) (hsym : ∀ a b, Adj a b → Adj b a)
    (hc : Consts W β Adj u v p m w ζ ω τ) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (T' : ℕ → Finset V)
    (hTk : T' k = insert w (T k)) (hT' : ∀ j, j ≠ k → T' j = T j) (h1 : ∀ j, 1 ≤ j → j < k → w ∈ T j) (h2 : ∀ j, k ≤ j → w ∉ T j) :
    ‖phi W β T' p P - phi W β T p P‖ ≤ if k = 1 then min (1/2) (ω 2 + S β 1 * τ 1 * ζ 1) else S β (k-1) * τ (k-1) * ω k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  set A := obs W β T p P (p - (j+1)) with hA
  set B := bk β T (j+1) A with hB
  -- bounds on the observable only involve layers ≥ k
  have hob : ‖off w A‖ ≤ ω (j+1+1) ∧ ‖dz w A‖ ≤ ζ (j+1) ∧ ‖off w B‖ ≤ ω (j+1) := by
    simpa [hA, hB] using obs_bounds (T := T) hs h0 hAd hP hP1 hm hw hc (m - (j+1)) (j+1) (by omega) (by omega)
  have hA' : obs W β T' p P (p - (j+1)) = A := obs_congr _ (fun i hi => hT' i (by omega)) (by omega)
  have e1 := phi_obs (W := W) (β := β) (T := T) (P := P) (p := p) (p - (j+1)) (by omega)
  have e2 := phi_obs (W := W) (β := β) (T := T') (P := P) (p := p) (p - (j+1)) (by omega)
  rw [show p - (p - (j+1)) = j + 1 by omega] at e1 e2
  have hd : phi W β T' p P - phi W β T p P = - phi W β T j (cD (phase (W (j+1))) (off w B)) := by
    rw [← e1, ← e2, hA', phi, phi, phi_congr (T := T') (T' := T) j (fun i _ hi => hT' i (by omega)), step, step]
    have hB' : bk β T' (j+1) A = deph {w} B := by rw [bk, hTk, deph_insert]; rfl
    rw [hB', ← phi_sub, ← cD_sub, ← hB]
    nth_rw 2 [split_off w B]
    rw [sub_add_cancel_left, show -off w B = (-1 : ℂ) • off w B by simp, cD_smul, phi_smul]; ring
  rw [hd, norm_neg]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · -- first layer
    rw [ite_eq_left rfl]
    have hB12 : ‖off w B‖ ≤ 1/2 := (norm_off _ _).trans (((norm_deph _ _).trans (norm_cM _ _)).trans ((norm_obs _).trans hP1))
    refine le_min ((norm_phi _ _).trans ((norm_cD _ _).trans hB12)) ?_
    set Q := deph (T 1) (cM' w (β 1) (dz w A)) with hQ
    have hTw : w ∉ T 1 := h2 1 le_rfl
    have hoff : off w B = deph (T 1) (oo w (β 1) (cM' w (β 1) A)) + (-(Complex.I * Real.sin (2 * β 1))) • (Q * Xo w) := by
      have hx : ∀ R : Op V, deph (T 1) (R * Xo w) = deph (T 1) R * Xo w := fun R => by
        ext x y; simp only [deph, mul_Xo]
        have : (∀ a ∈ T 1, x a = y a) ↔ ∀ a ∈ T 1, x a = flip w y a := forall₂_congr fun a ha => by
          rw [flip_ne (show a ≠ w from fun h => hTw (h ▸ ha))]
        simp only [this]
      rw [hB, bk, off_deph, cM_split w, off_cm1, deph_add, deph_smul, hx, dz_cM']
    have hQZ : IsZ w Q := by rw [hQ, ← dz_cM']; exact isZ_deph (isZ_dz w _) _
    have hQs : star Q = Q := by rw [hQ, star_deph, star_cM', star_dz, hA, star_obs hPs]
    have hQn : ‖Q‖ ≤ ζ 1 := (norm_deph _ _).trans ((norm_cM' _ _ _).trans hob.2.1)
    have htr : ∀ a, a ≠ w → a ∉ ball Adj u v (p - 1) → Triv a Q := fun a h ha =>
      triv_deph (triv_cM' h (triv_dz' h (support hs h0 hAd hP _ a ha)) _) _
    have hwM : w ∉ priv Adj u v p w := fun h => by
      simp only [priv, mem_filter, mem_univ, true_and] at h
      exact h.2.1 (ball_mono (by omega) hw')
    have hfl := first_layer Q hQZ hQs hs h0 (priv Adj u v p w) hwM (fun a ha => by
      have hne : a ≠ w := fun h => hwM (h ▸ ha)
      simp only [priv, mem_filter, mem_univ, true_and] at ha
      refine ⟨htr a hne ha.2.1, fun b hb => ?_⟩
      by_cases hbw : b = w
      · exact Or.inl hbw
      · exact Or.inr (htr b hbw fun hb' => hbw (ha.2.2 b (hAd _ _ _ hb) hb')))
    rw [← hc.t1] at hfl
    have ht := tau_nonneg hc 0 (by omega)
    rw [hoff, cD_add, phi_add, cD_smul, phi_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_phi _ _).trans ((norm_cD _ _).trans ((norm_deph _ _).trans ((norm_oo _ _ _).trans ?_)))
      rw [off_cM']; exact (norm_cM' _ _ _).trans hob.1
    · rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ S β 1 * (‖Q‖ * τ 1) := mul_le_mul_of_nonneg_left hfl (abs_nonneg _)
        _ ≤ S β 1 * (ζ 1 * τ 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQn ht) (abs_nonneg _)
        _ = _ := by ring
  · -- later layers
    rw [ite_eq_right (by omega)]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hpr : priv Adj u v p w = ∅ := by
      rw [priv, Finset.filter_eq_empty_iff]; rintro a - ⟨ha, hb, _⟩
      refine hb (ball_mono (r := p - m + 1) (by omega) ?_)
      simp only [ball, mem_union, mem_filter, mem_univ, true_and]
      exact Or.inr ⟨w, hw', hsym _ _ ha⟩
    have := state_off (T := T) hs h0 hc hpr i (by omega) (fun l a b => h1 l a (by omega)) (bk β T (i+1+1) A)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left hob.2.2 (mul_nonneg (abs_nonneg _) (tau_nonneg hc i (by omega)))

/-- all measurements of one node -/
lemma one_node (hs : ∀ k a b, W k a b = W k b a) (h0 : ∀ k a, W k a a = 0) (hAd : ∀ k a b, W k a b ≠ 0 → Adj a b)
    (hP : ∀ a, a ∉ ball Adj u v 0 → Triv a P) (hP1 : ‖P‖ ≤ 1/2) (hPs : star P = P) (hm1 : 1 ≤ m) (hm : m + 1 ≤ p)
    (hw : w ∉ ball Adj u v (p - m - 1)) (hw' : w ∈ ball Adj u v (p - m)) (hsym : ∀ a b, Adj a b → Adj b a)
    (hc : Consts W β Adj u v p m w ζ ω τ) (hT : ∀ j, w ∉ T j) :
    ‖phi W β (fun k => if 1 ≤ k ∧ k ≤ m then insert w (T k) else T k) p P - phi W β T p P‖ ≤ eps β m ζ ω τ := by
  have key : ∀ j, 1 ≤ j → j ≤ m → ‖phi W β (fun k => if 1 ≤ k ∧ k ≤ j then insert w (T k) else T k) p P - phi W β T p P‖
      ≤ min (1/2) (ω 2 + S β 1 * τ 1 * ζ 1) + ∑ k ∈ Icc 2 j, S β (k-1) * τ (k-1) * ω k := by
    intro j hj1
    induction j, hj1 using Nat.le_induction with
    | base =>
      intro _
      have := one_measurement (T := T) hs h0 hAd hP hP1 hPs hm hw hw' hsym hc 1 le_rfl hm1
        (fun k => if 1 ≤ k ∧ k ≤ 1 then insert w (T k) else T k) (by simp) (fun j hj => ite_eq_right (by omega)) (fun j a b => by omega) (fun j _ => hT j)
      simpa using this
    | succ j hj ih =>
      intro hjm
      have h1 := ih (by omega)
      have h2 := one_measurement (T := fun k => if 1 ≤ k ∧ k ≤ j then insert w (T k) else T k) hs h0 hAd hP hP1 hPs hm hw hw' hsym hc (j+1) (by omega) hjm
        (fun k => if 1 ≤ k ∧ k ≤ j+1 then insert w (T k) else T k) (by simp) (fun i hi => by
          by_cases h : 1 ≤ i ∧ i ≤ j
          · simp [h]; omega
          · rw [ite_eq_right h, ite_eq_right (by omega)])
        (fun i a b => by simp [a, show i ≤ j by omega]) (fun i hi => by simp [show ¬ i ≤ j by omega, hT i])
      rw [ite_eq_right (by omega)] at h2
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp)]
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
      ring
  exact key m hm1 le_rfl
end main

/-! ### The theorems of the paper -/
/-- projector on the cut states of the edge `{u, v}` -/
def cutP (u v : V) : Op V := diagonal fun x => if x u ≠ x v then 1 else 0
/-- the state `|+…+⟩⟨+…+|` -/
def plusState : Op V := fun _ _ => 1 / 2 ^ Fintype.card V
/-- density matrix after `k` layers (Schrödinger picture), started in `|+…+⟩⟨+…+|`. The nodes `T k` are measured in the `Z` basis
between cost layer `k` and mixer `k`, and the nodes `E k` right after mixer `k` (`E 0`: on the initial state) -/
def rho (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (T E : ℕ → Finset V) : ℕ → Op V
  | 0 => deph (E 0) plusState
  | k + 1 => deph (E (k+1)) (mixer (β (k+1)) * deph (T (k+1)) (cost (phase (W (k+1))) * rho W β T E k * star (cost (phase (W (k+1))))) * star (mixer (β (k+1))))
/-- probability that the edge `{u, v}` is cut after `p` layers -/
def cutProb (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (T E : ℕ → Finset V) (p : ℕ) (u v : V) : ℂ := trace (rho W β T E p * cutP u v)

lemma trace_deph (R : Finset V) (A B : Op V) : trace (deph R A * B) = trace (A * deph R B) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, deph]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : (∀ a ∈ R, y a = x a) ↔ ∀ a ∈ R, x a = y a := forall₂_congr fun _ _ => eq_comm
  simp only [this]; split <;> simp
lemma trace_layer (k : ℕ) (R A : Op V) :
    trace (mixer (β k) * deph (T k) (cost (phase (W k)) * R * star (cost (phase (W k)))) * star (mixer (β k)) * A) = trace (R * step W β T k A) := by
  rw [mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, trace_deph, mul_assoc, mul_assoc, trace_mul_comm]
  simp only [step, bk, cD, cM, mul_assoc]
lemma phi_eq_trace (k : ℕ) (A : Op V) : phi W β T k A = trace (rho W β T (fun _ => ∅) k * A) := by
  induction k generalizing A with
  | zero =>
    rw [phi, ev, rho, deph_empty]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, plusState, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  | succ k ih => rw [phi, ih, rho, deph_empty, trace_layer]

/-- `cutP - 1/2` -/
def cP (u v : V) : Op V := cutP u v - (1/2 : ℂ) • 1
lemma cP_eq (u v : V) : cP u v = diagonal fun x => if x u ≠ x v then (1/2 : ℂ) else -(1/2) := by
  ext x y; by_cases h : x = y
  · subst h; by_cases h' : x u = x v <;> simp [cP, cutP, h']; norm_num
  · simp [cP, cutP, h, Matrix.one_apply]
lemma norm_cP (u v : V) : ‖cP u v‖ ≤ 1/2 := by
  rw [cP_eq, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro x; split <;> norm_num
lemma star_cP (u v : V) : star (cP u v) = cP u v := by
  rw [cP_eq, star_eq_conjTranspose, diagonal_conjTranspose]; congr 1; ext x
  simp only [Pi.star_apply]; split <;> simp
lemma triv_cP {a : V} (h : a ∉ ball Adj u v 0) : Triv a (cP u v) := by
  simp only [ball, mem_insert, mem_singleton, not_or] at h
  rw [cP_eq]
  refine ⟨fun x y e => diagonal_apply_ne _ fun h' => e (by rw [h']), ?_⟩
  ext x y
  by_cases e : x = y
  · subst e; simp [cX, flip_ne (Ne.symm h.1), flip_ne (Ne.symm h.2)]
  · have : flip a x ≠ flip a y := fun h' => e (flip_inj.mp h')
    simp [cX, e, this]
lemma cutProb_eq (W : ℕ → V → V → ℝ) (T : ℕ → Finset V) (p : ℕ) : cutProb W β T (fun _ => ∅) p u v = phi W β T p (cP u v) + 1/2 := by
  rw [cutProb, ← phi_eq_trace, show cutP u v = cP u v + (1/2 : ℂ) • 1 by simp [cP], phi_add, phi_smul, phi_one]; ring

/-- standing assumptions: `W k a b = J_{ab} γ_k` is symmetric and vanishes unless `a` and `b` are linked -/
structure Model (W : ℕ → V → V → ℝ) (Adj : V → V → Prop) : Prop where
  symm : ∀ k a b, W k a b = W k b a
  loop : ∀ k a, W k a a = 0
  adj : ∀ k a b, W k a b ≠ 0 → Adj a b
  adjs : ∀ a b, Adj a b → Adj b a

/-- **Theorem 3 (early measurement).** Measuring nodes at distance `r` after mixer `p - r` or later does not change the cut probability.
The statement also allows further measurements `T` between cost layers and mixers. -/
theorem early_measurement (h : Model W Adj) (E : ℕ → Finset V) (hE : ∀ k, k < p → ∀ a ∈ E k, a ∉ ball Adj u v (p - k - 1)) (hEp : E p = ∅) :
    cutProb W β T E p u v = cutProb W β T (fun _ => ∅) p u v := by
  have hd : ∀ (R : Finset V) (A : Op V), (∀ a ∈ R, ∀ x y, x a ≠ y a → A x y = 0) → deph R A = A := fun R A hR => by
    ext x y; simp only [deph]; split
    · rfl
    · rename_i hn; push Not at hn; obtain ⟨a, ha, hxy⟩ := hn; exact (hR a ha x y hxy).symm
  have hs : ∀ a, a ∉ ball Adj u v 0 → Triv a (cutP u v) := fun a ha => by
    have h1 := triv_cP (Adj := Adj) ha
    have e : cutP u v = cP u v + (1/2 : ℂ) • 1 := by simp [cP]
    refine ⟨fun x y hxy => diagonal_apply_ne _ fun h' => hxy (by rw [h']), ?_⟩
    rw [e]; ext x y
    have h2 := congrFun (congrFun h1.2 x) y
    simp only [cX, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, flip_inj] at h2 ⊢; rw [h2]
  -- `A_{p-i-1}` commutes with `Z_a` for `a` outside `L_i`
  have hz : ∀ i a, a ∉ ball Adj u v i → ∀ x y, x a ≠ y a → obs W β T p (cutP u v) (i+1) x y = 0 := fun i a ha x y hxy => by
    have hb : bk β T (p - i) (obs W β T p (cutP u v) i) x y = 0 := (triv_deph (triv_cM (support h.symm h.loop h.adj hs i a ha) _) _).1 x y hxy
    rw [obs, step, cD_apply, hb, mul_zero]
  have key : ∀ i, i ≤ p → trace (rho W β T E (p - i) * obs W β T p (cutP u v) i) = cutProb W β T E p u v := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega), obs]
      obtain ⟨j, hj⟩ : ∃ j, p - i = j + 1 := ⟨p - i - 1, by omega⟩
      rw [hj, show p - (i + 1) = j by omega, ← trace_layer, rho, trace_deph, hd (E (j+1))]
      intro a ha
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [show j + 1 = p by omega, hEp] at ha; simp at ha
      · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
        have h1 := hE (j+1) (by omega) a ha
        rw [show p - (j+1) - 1 = l by omega] at h1
        exact hz l a h1
  have h0 := key p le_rfl
  rw [← h0, Nat.sub_self, rho, trace_deph, hd]
  · have h1 := phi_obs (W := W) (β := β) (T := T) (P := cutP u v) (p := p) p le_rfl
    rw [cutProb, ← phi_eq_trace, ← h1, Nat.sub_self, phi_eq_trace, rho, deph_empty]
  · intro a ha
    rcases Nat.eq_zero_or_pos p with h1 | hp
    · rw [← h1, hEp] at ha; simp at ha
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have h1 := hE 0 hp a ha
      exact hz q a (by simpa using h1)

/-- **Theorem 14 (Markov rule at any distance).** Every `w ∈ R` has distance `p - m w` from the edge, `1 ≤ m w ≤ p - 1`, and is measured
between cost layer `k` and mixer `k` for `k = 1, …, m w`. -/
theorem markov_rule (h : Model W Adj) (R : Finset V) (m : V → ℕ) (ζ ω τ : V → ℕ → ℝ)
    (hm : ∀ w ∈ R, 1 ≤ m w ∧ m w + 1 ≤ p) (hw : ∀ w ∈ R, w ∈ ball Adj u v (p - m w) ∧ w ∉ ball Adj u v (p - m w - 1))
    (hc : ∀ w ∈ R, Consts W β Adj u v p (m w) w (ζ w) (ω w) (τ w)) :
    ‖cutProb W β (fun k => R.filter fun w => 1 ≤ k ∧ k ≤ m w) (fun _ => ∅) p u v - cutProb W β (fun _ => ∅) (fun _ => ∅) p u v‖
      ≤ ∑ w ∈ R, eps β (m w) (ζ w) (ω w) (τ w) := by
  rw [cutProb_eq, cutProb_eq, add_sub_add_right_eq_sub]
  induction R using Finset.induction_on with
  | empty => simp
  | insert w R hwR ih =>
    have h1 := ih (fun a ha => hm a (mem_insert_of_mem ha)) (fun a ha => hw a (mem_insert_of_mem ha)) (fun a ha => hc a (mem_insert_of_mem ha))
    have hwi := mem_insert_self w R
    have h2 := one_node (T := fun k => R.filter fun w => 1 ≤ k ∧ k ≤ m w) (P := cP u v) h.symm h.loop h.adj (fun a ha => triv_cP ha) (norm_cP u v) (star_cP u v)
      (hm w hwi).1 (hm w hwi).2 (hw w hwi).2 (hw w hwi).1 h.adjs (hc w hwi) (fun j => by simp [hwR])
    have e : (fun k => (insert w R).filter fun a => 1 ≤ k ∧ k ≤ m a) = fun k => if 1 ≤ k ∧ k ≤ m w then insert w (R.filter fun a => 1 ≤ k ∧ k ≤ m a) else R.filter fun a => 1 ≤ k ∧ k ≤ m a := by
      funext k; rw [Finset.filter_insert]
    rw [e, Finset.sum_insert hwR]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h2 h1)

/-! ### Theorem 15 -/
lemma arc_mono {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) : arc a ≤ arc b := by
  have hp := Real.pi_pos
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (le_trans (by linarith) (le_min (by linarith) h0)) (min_le_left _ _) (min_le_min_left _ h)
/-- phase of the links between `w` and the nodes of `N` -/
def csum (t : V → ℝ) (w : V) (N : Finset V) (x : V → Bool) : ℝ := ∑ b ∈ N, t b * (1 - sg (x b) * sg (x w)) / 2
lemma exp_two_pi (n : ℤ) (a b : Bool) : Complex.exp (Complex.I * ((2 * Real.pi * n * (1 - sg a * sg b) / 2 : ℝ) : ℂ)) = 1 := by
  have h : sg a * sg b = 1 ∨ sg a * sg b = -1 := by cases a <;> cases b <;> simp [sg]
  rcases h with h | h
  · rw [h]; simp
  · rw [h, Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩
lemma csum_arc (t : V → ℝ) (w : V) (N : Finset V) : ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ ψ : (V → Bool) → ℝ,
    (∀ x, Complex.exp (Complex.I * csum t w N x) = z * Complex.exp (Complex.I * ψ x)) ∧ ∀ x, |ψ x| ≤ (∑ b ∈ N, near (2 * Real.pi) (t b)) / 2 := by
  induction N using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun _ => 0, by simp [csum], by simp⟩
  | insert a N ha ih =>
    obtain ⟨z, hz, ψ, h1, h2⟩ := ih
    set n := round (t a / (2 * Real.pi))
    set r := t a - 2 * Real.pi * n with hr
    refine ⟨Complex.exp (Complex.I * ((r / 2 : ℝ) : ℂ)) * z, ?_, fun x => -(r / 2) * (sg (x a) * sg (x w)) + ψ x, ?_, ?_⟩
    · rw [norm_mul, hz, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    · intro x
      have : csum t w (insert a N) x = 2 * Real.pi * n * (1 - sg (x a) * sg (x w)) / 2 + (r / 2 + (-(r / 2) * (sg (x a) * sg (x w)))) + csum t w N x := by
        rw [csum, Finset.sum_insert ha, csum, hr]; ring
      rw [this, Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add, Complex.exp_add, Complex.exp_add, h1 x, exp_two_pi, Complex.ofReal_add, mul_add, Complex.exp_add,
        Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    · intro x
      rw [Finset.sum_insert ha, add_div]
      refine (abs_add_le _ _).trans (add_le_add ?_ (h2 x))
      rw [abs_mul, abs_sg2, mul_one, abs_neg, abs_div]; simp [near, n, hr]

/-- weights after deleting the links of the nodes `X k` from cost layer `k` -/
def del (W : ℕ → V → V → ℝ) (X : ℕ → Finset V) (k : ℕ) (a b : V) : ℝ := if a ∈ X k ∨ b ∈ X k then 0 else W k a b
lemma del_model (h : Model W Adj) (X : ℕ → Finset V) : Model (del W X) Adj where
  symm k a b := by simp only [del, or_comm (a := a ∈ X k), h.symm k a b]
  loop k a := by simp only [del, h.loop]; split <;> rfl
  adj k a b hab := by simp only [del] at hab; split at hab; exacts [absurd rfl hab, h.adj k a b hab]
  adjs := h.adjs
/-- deleting the links of one more node -/
lemma phase_del (h : Model W Adj) (X X' : ℕ → Finset V) (k : ℕ) (w : V) (hX : X' k = insert w (X k)) (x : V → Bool) :
    phase (del W X k) x = phase (del W X' k) x + csum (del W X k w) w univ x := by
  have hM := del_model h X
  have e : ∀ a b, (if x a ≠ x b then del W X k a b else 0) = (if x a ≠ x b then del W X' k a b else 0)
      + ((if a = w then del W X k w b * (1 - sg (x b) * sg (x w)) / 2 else 0) + (if b = w then del W X k w a * (1 - sg (x a) * sg (x w)) / 2 else 0)) := by
    intro a b
    rw [ne_sg, ne_sg]
    by_cases ha : a = w <;> by_cases hb : b = w
    · subst ha; subst hb; simp [hM.loop, (del_model h X').loop]
    · subst ha; simp [hb, del, hX]; split <;> ring
    · subst hb; have := hM.symm k a b; simp only [del] at this; simp [ha, del, hX, this]
    · simp [ha, hb, del, hX]
  simp only [phase, e, Finset.sum_add_distrib, Finset.sum_ite_eq', csum, mem_univ, ite_true]
  have e2 : ∑ a, ∑ b, (if a = w then del W X k w b * (1 - sg (x b) * sg (x w)) / 2 else 0) = ∑ b, del W X k w b * (1 - sg (x b) * sg (x w)) / 2 := by
    rw [Finset.sum_comm]; simp
  rw [e2]; ring
lemma phi_congrW {W' : ℕ → V → V → ℝ} (k : ℕ) (h : ∀ j, 1 ≤ j → j ≤ k → W j = W' j) (A : Op V) : phi W β T k A = phi W' β T k A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih => rw [phi, phi, ih fun j h1 h2 => h j h1 (by omega)]; simp only [step, h (k + 1) (by omega) le_rfl]
lemma obs_congrW {W' : ℕ → V → V → ℝ} (i : ℕ) (h : ∀ j, j > p - i → W j = W' j) (hi : i ≤ p) : obs W β T p P i = obs W' β T p P i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [obs, obs, ih (fun j hj => h j (by omega)) (by omega)]; simp only [step, h (p - i) (by omega)]

/-- bound for deleting the links of `w` from cost layer `k` -/
def delc (W : ℕ → V → V → ℝ) (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p m : ℕ) (w : V) (k : ℕ) : ℝ :=
  arc ((∑ a ∈ Nk Adj u v p m k, near (2 * Real.pi) (W k w a)) / 2)

set_option maxHeartbeats 2000000 in
lemma one_deletion (h : Model W Adj) (X X' : ℕ → Finset V) (w : V) (m k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p)
    (hX : X' k = insert w (X k)) (hX' : ∀ j, j ≠ k → X' j = X j) (hm : m + 1 ≤ p) (hw : w ∉ ball Adj u v (p - m - 1)) :
    ‖phi (del W X') β T p (cP u v) - phi (del W X) β T p (cP u v)‖ ≤ if k ≤ m + 1 then delc W Adj u v p m w k else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hWj : ∀ i, i ≠ j + 1 → del W X i = del W X' i := fun i hi => by funext a b; simp only [del, hX' i hi]
  set A := obs (del W X) β T p (cP u v) (p - (j+1)) with hA
  have hA' : obs (del W X') β T p (cP u v) (p - (j+1)) = A := (obs_congrW _ (fun i hi => hWj i (by omega)) (by omega)).symm
  have e1 := phi_obs (W := del W X) (β := β) (T := T) (P := cP u v) (p := p) (p - (j+1)) (by omega)
  have e2 := phi_obs (W := del W X') (β := β) (T := T) (P := cP u v) (p := p) (p - (j+1)) (by omega)
  rw [show p - (p - (j+1)) = j + 1 by omega] at e1 e2
  set B := bk β T (j+1) A with hB
  have hBn : ‖B‖ ≤ 1/2 := ((norm_deph _ _).trans (norm_cM _ _)).trans ((norm_obs _).trans (norm_cP u v))
  have hM := del_model h X
  have hTr : ∀ a, a ∉ ball Adj u v (p - (j+1)) → Triv a B := fun a ha =>
    triv_deph (triv_cM (support hM.symm hM.loop hM.adj (fun a ha => triv_cP ha) _ a ha) _) _
  have hd : phi (del W X') β T p (cP u v) - phi (del W X) β T p (cP u v)
      = phi (del W X') β T j (cD (phase (del W X' (j+1))) (B - cD (csum (del W X (j+1) w) w univ) B)) := by
    rw [← e1, ← e2, hA', phi, phi, phi_congrW (W := del W X) (W' := del W X') j (fun i _ hi => hWj i (by omega)), ← phi_sub, step, step, ← hB, cD_sub]
    congr 2
    ext x y
    simp only [cD_apply, phase_del h X X' (j+1) w hX]
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hd]
  refine (norm_phi _ _).trans ((norm_cD _ _).trans ?_)
  have hwt : ∀ a, del W X (j+1) w a = 0 ∨ del W X (j+1) w a = W (j+1) w a := fun a => by simp only [del]; split <;> simp
  split
  · rename_i hkm
    have e : cD (csum (del W X (j+1) w) w univ) B = cD (csum (del W X (j+1) w) w (Nk Adj u v p m (j+1))) B := by
      ext x y; rw [cD_apply, cD_apply]
      by_cases hk' : j + 1 ≤ m
      · simp [Nk, hk']
      · obtain rfl : j = m := by omega
        by_cases hz : B x y = 0
        · simp [hz]
        · have hxy : ∀ a, a ∉ ball Adj u v (p - j - 1) → x a = y a := fun a ha => by
            by_contra hne; exact hz ((hTr a (by rwa [show p - (j+1) = p - j - 1 by omega])).1 x y hne)
          have hs' : ∀ z, csum (del W X (j+1) w) w univ z = csum (del W X (j+1) w) w (ball Adj u v (p - j - 1)) z
              + csum (del W X (j+1) w) w (univ \ ball Adj u v (p - j - 1)) z := fun z => by
            exact ((add_comm _ _).trans (Finset.sum_sdiff (subset_univ _))).symm
          have h2 : csum (del W X (j+1) w) w (univ \ ball Adj u v (p - j - 1)) x = csum (del W X (j+1) w) w (univ \ ball Adj u v (p - j - 1)) y := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [hxy a (mem_sdiff.mp ha).2, hxy w hw]
          congr 2; rw [hs', hs', h2]; simp only [Nk, hk', ite_false]; push_cast; ring
    obtain ⟨z, hz, ψ, h1, h2⟩ := csum_arc (del W X (j+1) w) w (Nk Adj u v p m (j+1))
    rw [e]
    refine (arc_lemma _ ψ z _ hz h1 h2 B).trans ?_
    have hmono : arc ((∑ b ∈ Nk Adj u v p m (j+1), near (2 * Real.pi) (del W X (j+1) w b)) / 2) ≤ delc W Adj u v p m w (j+1) := by
      refine arc_mono (div_nonneg (Finset.sum_nonneg fun _ _ => near_nonneg _ _) (by norm_num)) ?_
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
      rcases hwt a with h0 | h0 <;> rw [h0]
      simp [near]
    have h0 : 0 ≤ arc ((∑ b ∈ Nk Adj u v p m (j+1), near (2 * Real.pi) (del W X (j+1) w b)) / 2) :=
      arc_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => near_nonneg _ _) (by norm_num))
    nlinarith
  · rename_i hkm
    have hwb : w ∉ ball Adj u v (p - (j+1)) := fun hb => hw (ball_mono (by omega) hb)
    rw [cD_of_zero B, sub_self, norm_zero]
    intro x y hxy
    have hwxy : x w = y w := by by_contra hne; exact hxy ((hTr w hwb).1 x y hne)
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : del W X (j+1) w a = 0
    · simp [ha]
    · have : a ∉ ball Adj u v (p - (j+1)) := fun hb => hw (ball_mono (r := p - (j+1) + 1) (by omega) (by
        simp only [ball, mem_union, mem_filter, mem_univ, true_and]; exact Or.inr ⟨a, hb, hM.adj _ _ _ ha⟩))
      have h1 : x a = y a := by by_contra hne; exact hxy ((hTr a this).1 x y hne)
      rw [h1, hwxy]

/-- **Theorem 15 (deletion rule at any distance).** Every `w ∈ R` has distance at least `p - m w`; its links are deleted from all cost layers after layer `s w`. -/
theorem deletion_rule (h : Model W Adj) (R : Finset V) (m s : V → ℕ) (hm : ∀ w ∈ R, m w + 1 ≤ p) (hw : ∀ w ∈ R, w ∉ ball Adj u v (p - m w - 1)) :
    ‖cutProb (del W fun k => R.filter fun w => s w < k) β T (fun _ => ∅) p u v - cutProb W β T (fun _ => ∅) p u v‖
      ≤ ∑ w ∈ R, ∑ k ∈ Icc (s w + 1) (m w + 1), delc W Adj u v p (m w) w k := by
  rw [cutProb_eq, cutProb_eq, add_sub_add_right_eq_sub]
  induction R using Finset.induction_on with
  | empty =>
    have : (del W fun k => (∅ : Finset V).filter fun w => s w < k) = W := by funext k a b; simp [del]
    rw [this]; simp
  | insert w R hwR ih =>
    have h1 := ih (fun a ha => hm a (mem_insert_of_mem ha)) (fun a ha => hw a (mem_insert_of_mem ha))
    have hwi := mem_insert_self w R
    set X : ℕ → Finset V := fun k => R.filter fun a => s a < k with hX
    -- delete layer by layer, `k = s w + 1, …, p`
    have hnn : ∀ k, 0 ≤ delc W Adj u v p (m w) w k := fun k =>
      arc_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => near_nonneg _ _) (by norm_num))
    have key : ∀ n, n ≤ p - s w → ‖phi (del W fun k => if s w < k ∧ k ≤ s w + n then insert w (X k) else X k) β T p (cP u v) - phi (del W X) β T p (cP u v)‖
        ≤ ∑ k ∈ Icc (s w + 1) (s w + n), if k ≤ m w + 1 then delc W Adj u v p (m w) w k else 0 := by
      intro n; induction n with
      | zero =>
        intro _
        have : (fun k => if s w < k ∧ k ≤ s w + 0 then insert w (X k) else X k) = X := by funext k; rw [ite_eq_right (by omega)]
        rw [this]; simp
      | succ n ihn =>
        intro hn
        rw [show s w + (n+1) = (s w + n) + 1 by omega, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp)]
        refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ (ihn (by omega)))
        exact one_deletion h _ _ w (m w) (s w + n + 1) (by omega) (by omega) (by simp [show ¬ s w + n + 1 ≤ s w + n by omega]) (fun j hj => by
            by_cases hc : s w < j ∧ j ≤ s w + n
            · rw [ite_eq_left hc, ite_eq_left (by omega)]
            · rw [ite_eq_right hc, ite_eq_right (by omega)]) (hm w hwi) (hw w hwi)
    have h2 := key (p - s w) le_rfl
    have e : phi (del W fun k => (insert w R).filter fun a => s a < k) β T p (cP u v)
        = phi (del W fun k => if s w < k ∧ k ≤ s w + (p - s w) then insert w (X k) else X k) β T p (cP u v) := by
      refine phi_congrW p (fun k _ hk => ?_) _
      have : ((insert w R).filter fun a => s a < k) = if s w < k ∧ k ≤ s w + (p - s w) then insert w (X k) else X k := by
        rw [Finset.filter_insert]
        by_cases hc : s w < k
        · rw [ite_eq_left hc, ite_eq_left (by omega)]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
      funext a b; simp only [del, this]
    have hsum : (∑ k ∈ Icc (s w + 1) (s w + (p - s w)), if k ≤ m w + 1 then delc W Adj u v p (m w) w k else 0)
        ≤ ∑ k ∈ Icc (s w + 1) (m w + 1), delc W Adj u v p (m w) w k := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hnn k)
      simp only [mem_filter, mem_Icc] at hk ⊢; omega
    rw [e, Finset.sum_insert hwR]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h2.trans hsum) h1)

/-! ### Theorem 8: nodes at distance `p - 1`, unit weights -/
/-- unit weights: `W k a b = γ_k` on links -/
def unitW (Adj : V → V → Prop) [DecidableRel Adj] (γ : ℕ → ℝ) (k : ℕ) (a b : V) : ℝ := if Adj a b then γ k else 0
lemma unit_model (γ : ℕ → ℝ) (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a) : Model (unitW Adj γ) Adj where
  symm k a b := by simp only [unitW, show Adj a b ↔ Adj b a from ⟨hsym a b, hsym b a⟩]
  loop k a := by simp [unitW, hirr]
  adj k a b h := by by_contra hn; exact h (by simp [unitW, hn])
  adjs := hsym
/-- degree `d_w`, number `c_w` of links towards the edge, number `ℓ_w` of private shell neighbours -/
def deg (Adj : V → V → Prop) [DecidableRel Adj] (w : V) : ℕ := #{a | Adj w a}
def inner (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p : ℕ) (w : V) : ℕ := #{a ∈ ball Adj u v (p - 2) | Adj w a}
def nPriv (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p : ℕ) (w : V) : ℕ := #(priv Adj u v p w)

lemma near_zero (t : ℝ) : near t 0 = 0 := by simp [near]
lemma sum_near (t : ℝ) (γ : ℕ → ℝ) (k : ℕ) (w : V) (N : Finset V) : ∑ a ∈ N, near t (unitW Adj γ k w a) = #{a ∈ N | Adj w a} * near t (γ k) := by
  have : ∀ a, near t (unitW Adj γ k w a) = if Adj w a then near t (γ k) else 0 := fun a => by
    by_cases h : Adj w a <;> simp [unitW, h, near_zero]
  simp only [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- **Theorem 8, Eq. (5) (Markov rule).** -/
theorem markov_bound (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a) (γ : ℕ → ℝ) (hp : 2 ≤ p) (R : Finset V)
    (hR : ∀ w ∈ R, w ∈ ball Adj u v (p - 1) ∧ w ∉ ball Adj u v (p - 2)) :
    ‖cutProb (unitW Adj γ) β (fun k => if k = 1 then R else ∅) (fun _ => ∅) p u v - cutProb (unitW Adj γ) β (fun _ => ∅) (fun _ => ∅) p u v‖
      ≤ ∑ w ∈ R, |Real.sin (2 * β 1)| / 2 * Real.sin (min (Real.pi / 2) (inner Adj u v p w * near Real.pi (γ 2)))
          * |Real.cos (γ 1)| ^ nPriv Adj u v p w * Real.sqrt (1 - Real.cos (γ 1) ^ (2 * (deg Adj w - nPriv Adj u v p w))) := by
  set W := unitW Adj γ with hWdef
  have h := unit_model γ hsym hirr
  set z : V → ℕ → ℝ := fun w k => if k = 1 then min (1/2) (kap W Adj u v p 1 w 2 / 2) else 0 with hz
  set o : V → ℕ → ℝ := fun w k => if k = 1 then min (1/2) (S β 1 * z w 1) else 0 with ho
  have := markov_rule (β := β) h R (fun _ => 1) z o (fun w _ => tau1 W w (priv Adj u v p w)) (p := p) (fun w _ => ⟨le_rfl, by omega⟩)
    (fun w hw => by simpa [Nat.sub_sub] using hR w hw) (fun w hw => by
      refine ⟨by simp [hz], by simp [ho], by simp [ho], ?_, ?_, rfl, fun k h1 h2 => by omega⟩
      · intro k h1 h2; obtain rfl : k = 1 := by omega
        simp [hz, ho, hWdef]
      · intro k h1 h2; obtain rfl : k = 1 := by omega
        simp [ho])
  have e : (fun k => R.filter fun _ => 1 ≤ k ∧ k ≤ 1) = fun k => if k = 1 then R else ∅ := by
    funext k; by_cases hk : k = 1
    · subst hk; simp
    · simp only [hk, ite_false]; rw [Finset.filter_eq_empty_iff]; intro _ _; omega
  rw [e] at this
  refine this.trans (Finset.sum_le_sum fun w hw => ?_)
  have hk : kap W Adj u v p 1 w 2 = Real.sin (min (Real.pi / 2) (inner Adj u v p w * near Real.pi (γ 2))) := by
    rw [kap, Nk, ite_eq_right (by omega), sum_near]; simp [arc, inner, Nat.sub_sub]
  have hcos : ∀ a, Real.cos (W 1 w a) = if Adj w a then Real.cos (γ 1) else 1 := fun a => by
    by_cases ha : Adj w a <;> simp [hWdef, unitW, ha]
  have hsub : ∀ a ∈ priv Adj u v p w, Adj w a := fun a ha => by simp only [priv, mem_filter] at ha; exact ha.2.1
  have ht : tau1 W w (priv Adj u v p w) = |Real.cos (γ 1)| ^ nPriv Adj u v p w * Real.sqrt (1 - Real.cos (γ 1) ^ (2 * (deg Adj w - nPriv Adj u v p w))) := by
    have h1 : ∏ a ∈ priv Adj u v p w, |Real.cos (W 1 w a)| = |Real.cos (γ 1)| ^ nPriv Adj u v p w := by
      rw [Finset.prod_congr rfl fun a ha => by rw [hcos a, ite_eq_left (hsub a ha)], Finset.prod_const]; rfl
    have h2 : ∏ a ∈ univ \ priv Adj u v p w, Real.cos (W 1 w a) ^ 2 = Real.cos (γ 1) ^ (2 * (deg Adj w - nPriv Adj u v p w)) := by
      have : ∀ a, Real.cos (W 1 w a) ^ 2 = if Adj w a then Real.cos (γ 1) ^ 2 else 1 := fun a => by rw [hcos]; split <;> simp
      simp only [this]
      rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul, deg, nPriv, ← Finset.card_sdiff_of_subset (fun a ha => by simp [hsub a ha])]
      congr 3; ext a; simp [and_comm]
    rw [tau1, h1, h2]
  have hkn := kap_nonneg (W := W) (Adj := Adj) (u := u) (v := v) (p := p) 1 w 2
  have htn : 0 ≤ tau1 W w (priv Adj u v p w) := mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)
  have hS : 0 ≤ S β 1 := abs_nonneg _
  have : eps β 1 (z w) (o w) (fun _ => tau1 W w (priv Adj u v p w)) ≤ S β 1 * tau1 W w (priv Adj u v p w) * (kap W Adj u v p 1 w 2 / 2) := by
    simp only [eps, ho, hz]; simp
    exact Or.inr (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hS htn))
  refine this.trans (le_of_eq ?_)
  rw [hk, ht, S]; ring

lemma sin_mul_le (c : ℕ) (φ : ℝ) (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi / 2) (h : c * φ ≤ Real.pi / 2) : Real.sin (c * φ) ≤ c * Real.sin φ := by
  have hp := Real.pi_pos
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  induction c with
  | zero => simp
  | succ c ih =>
    push_cast at h ⊢
    have hc : (0 : ℝ) ≤ c * φ := by positivity
    rw [add_mul, one_mul, Real.sin_add]
    have h2 := ih (by nlinarith)
    have h3 : 0 ≤ Real.sin (c * φ) := Real.sin_nonneg_of_nonneg_of_le_pi hc (by nlinarith)
    nlinarith [Real.cos_le_one φ, Real.cos_le_one (c * φ)]
/-- `sin(min(π/2, c φ)) ≤ c sin φ` -/
lemma arc_le (c : ℕ) (φ : ℝ) (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi / 2) : arc (c * φ) ≤ c * Real.sin φ := by
  have hp := Real.pi_pos
  rcases le_total (c * φ) (Real.pi / 2) with h | h
  · rw [arc, min_eq_right h]; exact sin_mul_le c φ h0 h1 h
  · rw [arc, min_eq_left h, Real.sin_pi_div_two]
    have hc : (0 : ℝ) < c := by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp at h; linarith
      · exact_mod_cast hc
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (Nat.one_le_cast.mp (by exact_mod_cast hc : (1 : ℝ) ≤ c) : 1 ≤ c)
    have e : (c : ℝ) * (Real.pi / 2 / c) = Real.pi / 2 := by field_simp
    have h2 := sin_mul_le c (Real.pi / 2 / c) (by positivity) (div_le_self (by positivity) hc1) e.le
    rw [e, Real.sin_pi_div_two] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ h1 ?_) hc.le)
    · have : 0 ≤ Real.pi / 2 / c := by positivity
      linarith
    · rw [div_le_iff₀ hc]; linarith

/-- **Theorem 8, Eq. (6) (deletion rule): the links of `R` are deleted after the first cost layer.** -/
theorem deletion_bound (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a) (γ : ℕ → ℝ) (hp : 2 ≤ p) (R : Finset V)
    (hR : ∀ w ∈ R, w ∉ ball Adj u v (p - 2)) :
    ‖cutProb (del (unitW Adj γ) fun k => if 1 < k then R else ∅) β T (fun _ => ∅) p u v - cutProb (unitW Adj γ) β T (fun _ => ∅) p u v‖
      ≤ ∑ w ∈ R, Real.sin (min (Real.pi / 2) (inner Adj u v p w / 2 * near (2 * Real.pi) (γ 2))) := by
  have h := deletion_rule (β := β) (T := T) (p := p) (unit_model γ hsym hirr) R (fun _ => 1) (fun _ => 1) (fun w _ => by omega)
    (fun w hw => by simpa [Nat.sub_sub] using hR w hw)
  have e : (fun k => R.filter fun _ => 1 < k) = fun k => if 1 < k then R else ∅ := by
    funext k; by_cases hk : 1 < k <;> simp [hk]
  rw [e] at h
  refine h.trans (Finset.sum_le_sum fun w _ => le_of_eq ?_)
  rw [show (1 + 1 : ℕ) = 2 from rfl, Finset.Icc_self, Finset.sum_singleton, delc, Nk, ite_eq_right (by omega), sum_near, arc]
  simp only [inner, Nat.sub_sub]; congr 2; ring
/-- the second inequality in Eq. (6): `∑ c_w |sin(γ_2/2)|` -/
theorem deletion_bound' (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a) (γ : ℕ → ℝ) (hp : 2 ≤ p) (R : Finset V)
    (hR : ∀ w ∈ R, w ∉ ball Adj u v (p - 2)) :
    ‖cutProb (del (unitW Adj γ) fun k => if 1 < k then R else ∅) β T (fun _ => ∅) p u v - cutProb (unitW Adj γ) β T (fun _ => ∅) p u v‖
      ≤ ∑ w ∈ R, inner Adj u v p w * |Real.sin (γ 2 / 2)| := by
  refine (deletion_bound hsym hirr γ hp R hR).trans (Finset.sum_le_sum fun w _ => ?_)
  have hp := Real.pi_pos
  set n := round (γ 2 / (2 * Real.pi))
  have hn : near (2 * Real.pi) (γ 2) = |γ 2 - 2 * Real.pi * n| := rfl
  have h1 : near (2 * Real.pi) (γ 2) / 2 ≤ Real.pi / 2 := by
    have h := abs_sub_round (γ 2 / (2 * Real.pi))
    have e : γ 2 - 2 * Real.pi * n = 2 * Real.pi * (γ 2 / (2 * Real.pi) - n) := by field_simp
    rw [hn, e, abs_mul, abs_of_pos (by positivity)]; nlinarith
  have h2 : Real.sin (near (2 * Real.pi) (γ 2) / 2) = |Real.sin (γ 2 / 2)| := by
    have e : |Real.sin (γ 2 / 2)| = |Real.sin ((γ 2 - 2 * Real.pi * n) / 2)| := by
      rw [show (γ 2 - 2 * Real.pi * n) / 2 = γ 2 / 2 - n * Real.pi by ring, Real.sin_sub_int_mul_pi, abs_mul]; simp
    rw [e, hn, ← abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (x := |γ 2 - 2 * Real.pi * n| / 2) (by positivity) (by rw [← hn]; linarith))]
    rcases abs_cases (γ 2 - 2 * Real.pi * n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [neg_div, Real.sin_neg, abs_neg]
  have h3 := arc_le (inner Adj u v p w) _ (div_nonneg (near_nonneg _ _) (by norm_num)) h1
  rw [h2, arc] at h3
  rwa [show (inner Adj u v p w : ℝ) / 2 * near (2 * Real.pi) (γ 2) = inner Adj u v p w * (near (2 * Real.pi) (γ 2) / 2) by ring]

end QAOA

#print axioms QAOA.support
#print axioms QAOA.early_measurement
#print axioms QAOA.arc_lemma
#print axioms QAOA.markov_bound
#print axioms QAOA.deletion_bound
#print axioms QAOA.deletion_bound'
#print axioms QAOA.markov_rule
#print axioms QAOA.deletion_rule
#print axioms QAOA.phi_eq_trace

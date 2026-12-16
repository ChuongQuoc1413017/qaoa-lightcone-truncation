/-
Early measurement and truncation of QAOA light cones: formal verification, second file.

Theorem and equation numbers refer to the paper. Main results: `markov_le_deletion`, `markov_small` (Corollary 10), `markov_last_mixer`,
`deletion_last_mixer` (Corollary 11), `cut_fraction` (Corollary 12), `readout_bound` (Eq. (3)), `exact_decomposition` (Theorem 6),
`classical_shell` (Corollary 4), `schedule_correct`, `schedule_width`, `register_upper`, `register_exact` (Proposition 5).
-/
module
public import QAOA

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
variable {W : ℕ → V → V → ℝ} {β : ℕ → ℝ} {T : ℕ → Finset V} {p : ℕ}
variable {Adj : V → V → Prop} [DecidableRel Adj] {u v : V}

/-! ### Corollary 10 -/
lemma near_le (t x : ℝ) (ht : 0 < t) (n : ℤ) : near t x ≤ |x - t * n| := by
  have h := round_le (x / t) n
  have e : ∀ m : ℤ, |x - t * m| = t * |x / t - m| := fun m => by
    rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]; congr 1; field_simp
  rw [near, e, e]; exact mul_le_mul_of_nonneg_left h ht.le
lemma near_half (t x : ℝ) (ht : 0 < t) : near t x ≤ t / 2 := by
  have h := abs_sub_round (x / t)
  have e : |x - t * round (x / t)| = t * |x / t - round (x / t)| := by
    rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]; congr 1; field_simp
  rw [near, e]; nlinarith
lemma near_pi_le (x : ℝ) : near Real.pi x ≤ near (2 * Real.pi) x := by
  have := near_le Real.pi x Real.pi_pos (2 * round (x / (2 * Real.pi)))
  refine this.trans (le_of_eq ?_); rw [near]; push_cast; ring_nf
lemma sin_near_pi (x : ℝ) : Real.sin (near Real.pi x) = |Real.sin x| := by
  have hp := Real.pi_pos
  have h1 := near_half Real.pi x hp
  have e : |Real.sin x| = |Real.sin (x - Real.pi * round (x / Real.pi))| := by
    rw [mul_comm, Real.sin_sub_int_mul_pi, abs_mul]; simp
  rw [e, near] at *
  rw [← abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg (x - Real.pi * round (x / Real.pi))) (by linarith))]
  rcases abs_cases (x - Real.pi * round (x / Real.pi)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  rw [Real.sin_neg, abs_neg]
lemma sin_near_two_pi (x : ℝ) : Real.sin (near (2 * Real.pi) x / 2) = |Real.sin (x / 2)| := by
  rw [← sin_near_pi]; congr 1
  have e : x / (2 * Real.pi) = x / 2 / Real.pi := by field_simp
  rw [near, near, e, ← abs_of_pos (show (0:ℝ) < 2 by norm_num), ← abs_div, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  congr 1; ring
lemma mul_le_one' {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by nlinarith
lemma arc_le_one (a : ℝ) : arc a ≤ 1 := Real.sin_le_one _
lemma half_arc_two (φ : ℝ) (h : 0 ≤ φ) : arc (2 * φ) / 2 ≤ arc φ := by
  have hp := Real.pi_pos
  rcases le_total (2 * φ) (Real.pi / 2) with h1 | h1
  · rw [arc, arc, min_eq_right h1, min_eq_right (by linarith), Real.sin_two_mul]
    have h2 := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
    nlinarith [Real.cos_le_one φ]
  · have h2 : arc (Real.pi / 6) ≤ arc φ := arc_mono (by positivity) (by linarith)
    have h3 : arc (Real.pi / 6) = 1 / 2 := by rw [arc, min_eq_right (by linarith), Real.sin_pi_div_six]
    linarith [arc_le_one (2 * φ)]

/-- the Markov term of Theorem 8 for a node with degree `d`, `c` links towards the edge and `l` private neighbours -/
def mTerm (b1 g1 g2 : ℝ) (d c l : ℕ) : ℝ :=
  |Real.sin (2 * b1)| / 2 * Real.sin (min (Real.pi / 2) (c * near Real.pi g2)) * |Real.cos g1| ^ l * Real.sqrt (1 - Real.cos g1 ^ (2 * (d - l)))
/-- the deletion term of Theorem 8 -/
def dTerm (g2 : ℝ) (c : ℕ) : ℝ := Real.sin (min (Real.pi / 2) (c / 2 * near (2 * Real.pi) g2))

/-- **Corollary 10, first part**: the Markov term is at most the deletion term. -/
theorem markov_le_deletion (b1 g1 g2 : ℝ) (d c l : ℕ) : mTerm b1 g1 g2 d c l ≤ dTerm g2 c := by
  have h0 : 0 ≤ (c : ℝ) * near Real.pi g2 := mul_nonneg (Nat.cast_nonneg _) (near_nonneg _ _)
  have h1 : arc (c * near Real.pi g2) / 2 ≤ dTerm g2 c := by
    have := half_arc_two (c / 2 * near (2 * Real.pi) g2) (mul_nonneg (by positivity) (near_nonneg _ _))
    refine le_trans (div_le_div_of_nonneg_right (arc_mono h0 ?_) (by norm_num)) this
    have := mul_le_mul_of_nonneg_left (near_pi_le g2) (Nat.cast_nonneg (α := ℝ) c); linarith
  have ha := arc_nonneg h0
  have hs : |Real.sin (2 * b1)| ≤ 1 := Real.abs_sin_le_one _
  have hc : |Real.cos g1| ^ l ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have hq : Real.sqrt (1 - Real.cos g1 ^ (2 * (d - l))) ≤ 1 := by
    refine (Real.sqrt_le_sqrt (y := 1) ?_).trans (by simp)
    rw [pow_mul]; linarith [pow_nonneg (sq_nonneg (Real.cos g1)) (d - l)]
  have hc0 : 0 ≤ |Real.cos g1| ^ l := by positivity
  have e : mTerm b1 g1 g2 d c l = arc (c * near Real.pi g2) / 2 * (|Real.sin (2 * b1)| * (|Real.cos g1| ^ l * Real.sqrt (1 - Real.cos g1 ^ (2 * (d - l))))) := by
    rw [mTerm, arc]; ring
  rw [e]
  have h2 : |Real.sin (2 * b1)| * (|Real.cos g1| ^ l * Real.sqrt (1 - Real.cos g1 ^ (2 * (d - l)))) ≤ 1 :=
    mul_le_one' hs (by positivity) (mul_le_one' hc (Real.sqrt_nonneg _) hq)
  exact (mul_le_of_le_one_right (by positivity) h2).trans h1

lemma mTerm_le (b1 g1 g2 : ℝ) (d c l : ℕ) :
    mTerm b1 g1 g2 d c l ≤ 1 / 2 * |Real.sin (2 * b1) * Real.sin g1 * Real.sin g2| * (c * Real.sqrt ((d - l : ℕ) : ℝ)) := by
  have h1 : Real.sin (min (Real.pi / 2) (c * near Real.pi g2)) ≤ c * |Real.sin g2| := by
    have := arc_le c (near Real.pi g2) (near_nonneg _ _) (near_half _ _ Real.pi_pos)
    rwa [sin_near_pi] at this
  have h0 : 0 ≤ Real.sin (min (Real.pi / 2) (c * near Real.pi g2)) := arc_nonneg (mul_nonneg (Nat.cast_nonneg _) (near_nonneg _ _))
  have hc : |Real.cos g1| ^ l ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 : Real.sqrt (1 - Real.cos g1 ^ (2 * (d - l))) ≤ |Real.sin g1| * Real.sqrt ((d - l : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hb := one_add_mul_le_pow (a := -(Real.sin g1 ^ 2)) (by nlinarith [Real.sin_sq_le_one g1]) (d - l)
    have e : Real.cos g1 ^ 2 = 1 + -(Real.sin g1 ^ 2) := by linarith [Real.sin_sq_add_cos_sq g1]
    rw [pow_mul, e]; linarith
  rw [mTerm, abs_mul, abs_mul]
  calc _ ≤ |Real.sin (2 * b1)| / 2 * (c * |Real.sin g2|) * 1 * (|Real.sin g1| * Real.sqrt ((d - l : ℕ) : ℝ)) := by gcongr
    _ = _ := by ring

/-- **Corollary 10, second part.** -/
theorem markov_small (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a) (γ : ℕ → ℝ) (hp : 2 ≤ p) (R : Finset V)
    (hR : ∀ w ∈ R, w ∈ ball Adj u v (p - 1) ∧ w ∉ ball Adj u v (p - 2)) :
    ‖cutProb (unitW Adj γ) β (fun k => if k = 1 then R else ∅) (fun _ => ∅) p u v - cutProb (unitW Adj γ) β (fun _ => ∅) (fun _ => ∅) p u v‖
      ≤ 1 / 2 * |Real.sin (2 * β 1) * Real.sin (γ 1) * Real.sin (γ 2)| * ∑ w ∈ R, inner Adj u v p w * Real.sqrt ((deg Adj w - nPriv Adj u v p w : ℕ) : ℝ) := by
  rw [Finset.mul_sum]
  exact (markov_bound hsym hirr γ hp R hR).trans (Finset.sum_le_sum fun w _ => mTerm_le _ _ _ _ _ _)

/-! ### Corollary 11: the last mixer at `p = 2` -/
lemma off_cP (a : V) : off a (cP u v) = 0 := by
  rw [cP_eq]; ext x y
  by_cases h : x = y
  · subst h; simp [off]
  · simp [off, h]
/-- if, inside the edge, `w` is only linked to `a`, then the last mixer enters: general estimate for a phase `φ` of the link `w a` -/
lemma last_mixer {a w : V} (β : ℕ → ℝ) (T : ℕ → Finset V) (φ ψ : (V → Bool) → ℝ) (z : ℂ) (α : ℝ) (hz : ‖z‖ = 1)
    (h : ∀ x, Complex.exp (Complex.I * φ x) = z * Complex.exp (Complex.I * ψ x)) (hψ : ∀ x, |ψ x| ≤ α)
    (hφ : ∀ x y, x a = y a → x w = y w → φ x = φ y) (hw : Triv w (cP u v)) :
    ‖bk β T 2 (cP u v) - cD φ (bk β T 2 (cP u v))‖ ≤ S β 2 * arc α := by
  set B := bk β T 2 (cP u v) with hB
  have hBw : Triv w B := triv_deph (triv_cM hw _) _
  have hO : ‖off a B‖ ≤ S β 2 * (1/2) := by
    have h1 := (back_mixer (β := β) (T := T) (w := a) 2 (cP u v) (norm_cP u v)).1.trans (min_le_right _ _)
    rw [off_cP, norm_zero, zero_add] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((norm_dz _ _).trans (norm_cP u v)) (abs_nonneg _))
  have e : B - cD φ B = off a B - cD φ (off a B) := by
    ext x y
    simp only [Matrix.sub_apply, cD_apply, off]
    by_cases hx : x a = y a
    · by_cases hx' : x w = y w
      · simp [hx, hφ x y hx hx']
      · simp [hx, hBw.1 x y hx']
    · simp [hx]
  rw [e]
  refine (arc_lemma φ ψ z α hz h hψ _).trans ?_
  have : 0 ≤ arc α := arc_nonneg ((abs_nonneg _).trans (hψ fun _ => false))
  nlinarith

/-- first measured layer with a given bound on the dependence on `w` (Theorem 8, steps 2 to 4) -/
lemma first_measurement (h : Model W Adj) {w : V} (hp : 2 ≤ p) (hw : w ∉ ball Adj u v (p - 2)) (hw' : w ∈ ball Adj u v (p - 1)) (T T' : ℕ → Finset V)
    (hT1 : T' 1 = insert w (T 1)) (hT : ∀ j, j ≠ 1 → T' j = T j) (hwT : w ∉ T 1) (z : ℝ) (hz : ‖dz w (obs W β T p (cP u v) (p - 1))‖ ≤ z) :
    ‖phi W β T' p (cP u v) - phi W β T p (cP u v)‖ ≤ S β 1 * tau1 W w (priv Adj u v p w) * z := by
  set A := obs W β T p (cP u v) (p - 1) with hA
  have hsup := support (T := T) (β := β) (p := p) h.symm h.loop h.adj (fun a ha => triv_cP (u := u) (v := v) ha)
  have hoffA : off w A = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, p - 1 = i + 1 := ⟨p - 2, by omega⟩
    have h0 : off w (bk β T (p - i) (obs W β T p (cP u v) i)) = 0 := triv_off (triv_deph (triv_cM (hsup i w (by rwa [show i = p - 2 by omega])) _) _)
    rw [hA, hi, obs, step, off_cD, h0]
    simp [cD]
  have hA' : obs W β T' p (cP u v) (p - 1) = A := obs_congr _ (fun i hi => hT i (by omega)) (by omega)
  have e1 := phi_obs (W := W) (β := β) (T := T) (P := cP u v) (p := p) (p - 1) (by omega)
  have e2 := phi_obs (W := W) (β := β) (T := T') (P := cP u v) (p := p) (p - 1) (by omega)
  rw [show p - (p - 1) = 0 + 1 by omega] at e1 e2
  set B := bk β T 1 A with hB
  have hd : phi W β T' p (cP u v) - phi W β T p (cP u v) = - ev (cD (phase (W 1)) (off w B)) := by
    rw [← e1, ← e2, hA', phi, phi, phi, phi, step, step]
    have hB' : bk β T' (0 + 1) A = deph {w} B := by rw [bk, show (0 + 1 : ℕ) = 1 from rfl, hT1, deph_insert]; rfl
    have hs : deph {w} B = B + (-1 : ℂ) • off w B := by nth_rw 2 [split_off w B]; simp
    rw [hB', hs, cD_add, ev_add, cD_smul, ev_smul]
    change _ - ev (cD (phase (W 1)) B) = _
    rw [show (0 + 1 : ℕ) = 1 from rfl]; ring
  rw [hd, norm_neg]
  set Q := deph (T 1) (cM' w (β 1) (dz w A)) with hQ
  have hoff : off w B = (-(Complex.I * Real.sin (2 * β 1))) • (Q * Xo w) := by
    have hx : ∀ R : Op V, deph (T 1) (R * Xo w) = deph (T 1) R * Xo w := fun R => by
      ext x y; simp only [deph, mul_Xo]
      have : (∀ a ∈ T 1, x a = y a) ↔ ∀ a ∈ T 1, x a = flip w y a := forall₂_congr fun a ha => by
        rw [flip_ne (show a ≠ w from fun h => hwT (h ▸ ha))]
      simp only [this]
    have h0 : oo w (β 1) (cM' w (β 1) A) = 0 := by
      rw [oo, off_cM', hoffA]; ext x y; simp [cM', cX]
    rw [hB, bk, off_deph, cM_split w, off_cm1, h0, zero_add, deph_smul, hx, dz_cM']
  have hQZ : IsZ w Q := by rw [hQ, ← dz_cM']; exact isZ_deph (isZ_dz w _) _
  have hQs : star Q = Q := by rw [hQ, star_deph, star_cM', star_dz, hA, star_obs (star_cP u v)]
  have hQn : ‖Q‖ ≤ z := (norm_deph _ _).trans ((norm_cM' _ _ _).trans hz)
  have htr : ∀ a, a ≠ w → a ∉ ball Adj u v (p - 1) → Triv a Q := fun a hne ha =>
    triv_deph (triv_cM' hne (triv_dz' hne (hsup _ a ha)) _) _
  have hwM : w ∉ priv Adj u v p w := fun hh => by
    simp only [priv, mem_filter, mem_univ, true_and] at hh; exact hh.2.1 hw'
  have hfl := first_layer Q hQZ hQs h.symm h.loop (priv Adj u v p w) hwM (fun a ha => by
    have hne : a ≠ w := fun hh => hwM (hh ▸ ha)
    simp only [priv, mem_filter, mem_univ, true_and] at ha
    refine ⟨htr a hne ha.2.1, fun b hb => ?_⟩
    by_cases hbw : b = w
    · exact Or.inl hbw
    · exact Or.inr (htr b hbw fun hb' => hbw (ha.2.2 b (h.adj _ _ _ hb) hb')))
  have ht : 0 ≤ tau1 W w (priv Adj u v p w) := mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)
  rw [hoff, cD_smul, ev_smul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ S β 1 * (‖Q‖ * tau1 W w (priv Adj u v p w)) := mul_le_mul_of_nonneg_left hfl (abs_nonneg _)
    _ ≤ S β 1 * (z * tau1 W w (priv Adj u v p w)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQn ht) (abs_nonneg _)
    _ = _ := by ring

/-- dependence of `A_1` on `w` at `p = 2` (twice the norm is `‖O_0 - O_1‖`): `κ_w / 2` with the improvement of Corollary 11 -/
def kap2 (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (β γ : ℕ → ℝ) (w : V) : ℝ :=
  if inner Adj u v 2 w = 1 then |Real.sin (2 * β 2) * Real.sin (γ 2)| else Real.sin (min (Real.pi / 2) (inner Adj u v 2 w * near Real.pi (γ 2)))

lemma one_link {w : V} (h : inner Adj u v 2 w = 1) : ∃ a ∈ ball Adj u v 0, Adj w a ∧ ∀ b ∈ ball Adj u v 0, Adj w b → b = a := by
  rw [inner, Finset.card_eq_one] at h
  obtain ⟨a, ha⟩ := h
  have h1 : a ∈ ({a} : Finset V) := mem_singleton_self a
  rw [← ha] at h1; simp only [mem_filter] at h1
  exact ⟨a, h1.1, h1.2, fun b hb hwb => by
    have : b ∈ ({a} : Finset V) := by rw [← ha]; exact mem_filter.mpr ⟨hb, hwb⟩
    simpa using this⟩

lemma dz_A1 (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a) (γ : ℕ → ℝ) (T : ℕ → Finset V) {w : V} (hw : w ∉ ball Adj u v 0) :
    ‖dz w (obs (unitW Adj γ) β T 2 (cP u v) 1)‖ ≤ kap2 Adj u v β γ w / 2 := by
  have h := unit_model γ hsym hirr
  have hB : Triv w (bk β T 2 (cP u v)) := triv_deph (triv_cM (triv_cP hw) _) _
  have hb : deph {w} (bk β T 2 (cP u v)) = bk β T 2 (cP u v) := by
    ext x y; by_cases e : x w = y w
    · simp [deph, e]
    · simp [deph, e, hB.1 x y e]
  change ‖dz w (step (unitW Adj γ) β T 2 (cP u v))‖ ≤ _
  unfold kap2
  split
  · rename_i h1
    obtain ⟨a, ha, hwa, hu⟩ := one_link h1
    have key : ‖deph {w} (bk β T 2 (cP u v)) - cD (dph (unitW Adj γ 2) w) (deph {w} (bk β T 2 (cP u v)))‖ ≤ |Real.sin (2 * β 2) * Real.sin (γ 2)| := by
      rw [hb]
      have e : cD (dph (unitW Adj γ 2) w) (bk β T 2 (cP u v)) = cD (lsum (unitW Adj γ 2 w) w {a}) (bk β T 2 (cP u v)) := by
        ext x y; rw [cD_apply, cD_apply, dph_eq _ (h.symm 2) (h.loop 2), dph_eq _ (h.symm 2) (h.loop 2)]
        by_cases hz : bk β T 2 (cP u v) x y = 0
        · simp [hz]
        · have hxy : ∀ b, b ∉ ball Adj u v 0 → x b = y b := fun b hb' => by
            by_contra hne; exact hz ((triv_deph (triv_cM (triv_cP hb') _) _).1 x y hne)
          have hs : lsum (unitW Adj γ 2 w) w univ y - lsum (unitW Adj γ 2 w) w univ x = lsum (unitW Adj γ 2 w) w {a} y - lsum (unitW Adj γ 2 w) w {a} x := by
            simp only [lsum, ← Finset.sum_sub_distrib]
            symm; refine Finset.sum_subset (subset_univ _) fun b _ hb' => ?_
            by_cases hbb : b ∈ ball Adj u v 0
            · have : ¬ Adj w b := fun hh => hb' (by simpa using hu b hbb hh)
              simp [unitW, this]
            · rw [hxy b hbb, hxy w hw]; ring
          congr 3; exact_mod_cast hs
      rw [e]
      obtain ⟨z, hz, ψ, h2, h3⟩ := lsum_arc (unitW Adj γ 2 w) w {a}
      refine (last_mixer (a := a) β T _ ψ z _ hz h2 h3 (fun x y hx hy => by simp [lsum, hx, hy]) (triv_cP hw)).trans (le_of_eq ?_)
      rw [Finset.sum_singleton, unitW, ite_eq_left hwa, arc, min_eq_right (near_half _ _ Real.pi_pos), sin_near_pi, S, abs_mul]
    have := dz_cD_norm (unitW Adj γ 2) w (bk β T 2 (cP u v)) _ key
    rw [triv_dz hB, norm_zero, add_zero] at this; exact this
  · have := (back_cost (m := 1) (p := 2) (W := unitW Adj γ) (Adj := Adj) (u := u) (v := v) (β := β) (T := T) h.symm h.loop 2 (cP u v) (norm_cP u v)
      (fun _ a ha => (triv_deph (triv_cM (triv_cP ha) _) _).1) hw).2.trans (min_le_right _ _)
    rw [triv_dz hB, norm_zero, add_zero, kap, Nk, ite_eq_right (by omega), sum_near] at this
    exact this

lemma tau1_unit (γ : ℕ → ℝ) (w : V) : tau1 (unitW Adj γ) w (priv Adj u v p w)
    = |Real.cos (γ 1)| ^ nPriv Adj u v p w * Real.sqrt (1 - Real.cos (γ 1) ^ (2 * (deg Adj w - nPriv Adj u v p w))) := by
  have hcos : ∀ a, Real.cos (unitW Adj γ 1 w a) = if Adj w a then Real.cos (γ 1) else 1 := fun a => by
    by_cases ha : Adj w a <;> simp [unitW, ha]
  have hsub : ∀ a ∈ priv Adj u v p w, Adj w a := fun a ha => by simp only [priv, mem_filter] at ha; exact ha.2.1
  have h1 : ∏ a ∈ priv Adj u v p w, |Real.cos (unitW Adj γ 1 w a)| = |Real.cos (γ 1)| ^ nPriv Adj u v p w := by
    rw [Finset.prod_congr rfl fun a ha => by rw [hcos a, ite_eq_left (hsub a ha)], Finset.prod_const]; rfl
  have h2 : ∏ a ∈ univ \ priv Adj u v p w, Real.cos (unitW Adj γ 1 w a) ^ 2 = Real.cos (γ 1) ^ (2 * (deg Adj w - nPriv Adj u v p w)) := by
    have : ∀ a, Real.cos (unitW Adj γ 1 w a) ^ 2 = if Adj w a then Real.cos (γ 1) ^ 2 else 1 := fun a => by rw [hcos]; split <;> simp
    simp only [this]
    rw [← Finset.prod_filter, Finset.prod_const, ← pow_mul, deg, nPriv, ← Finset.card_sdiff_of_subset (fun a ha => by simp [hsub a ha])]
    congr 3; ext a; simp [and_comm]
  rw [tau1, h1, h2]

/-- **Corollary 11, Markov rule.** -/
theorem markov_last_mixer (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a) (γ : ℕ → ℝ) (R : Finset V)
    (hR : ∀ w ∈ R, w ∈ ball Adj u v 1 ∧ w ∉ ball Adj u v 0) :
    ‖cutProb (unitW Adj γ) β (fun k => if k = 1 then R else ∅) (fun _ => ∅) 2 u v - cutProb (unitW Adj γ) β (fun _ => ∅) (fun _ => ∅) 2 u v‖
      ≤ ∑ w ∈ R, |Real.sin (2 * β 1)| / 2 * kap2 Adj u v β γ w * |Real.cos (γ 1)| ^ nPriv Adj u v 2 w * Real.sqrt (1 - Real.cos (γ 1) ^ (2 * (deg Adj w - nPriv Adj u v 2 w))) := by
  have h := unit_model γ hsym hirr
  rw [cutProb_eq, cutProb_eq, add_sub_add_right_eq_sub]
  induction R using Finset.induction_on with
  | empty => simp
  | insert w R hwR ih =>
    have hwi := hR w (mem_insert_self w R)
    have h1 := ih fun a ha => hR a (mem_insert_of_mem ha)
    have h2 := first_measurement (p := 2) (β := β) h le_rfl hwi.2 hwi.1 (fun k => if k = 1 then R else ∅) (fun k => if k = 1 then insert w R else ∅)
      (by simp) (fun j hj => by simp [hj]) (by simpa using hwR) _ (dz_A1 hsym hirr γ _ hwi.2)
    rw [Finset.sum_insert hwR]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h2.trans (le_of_eq ?_)) h1)
    rw [tau1_unit, S]; ring

/-- deletion term with the improvement of Corollary 11 -/
def del2 (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (β γ : ℕ → ℝ) (w : V) : ℝ :=
  if inner Adj u v 2 w = 1 then |Real.sin (2 * β 2) * Real.sin (γ 2 / 2)| else Real.sin (min (Real.pi / 2) (inner Adj u v 2 w / 2 * near (2 * Real.pi) (γ 2)))

set_option maxHeartbeats 1000000 in
/-- deleting the last-layer links of a node with one link to the edge -/
lemma one_deletion_last (h : Model W Adj) (X : ℕ → Finset V) (a w : V) (hw : w ∉ ball Adj u v 0) (hwX : w ∉ X 2) (haX : a ∉ X 2)
    (hu : ∀ b ∈ ball Adj u v 0, Adj w b → b = a) :
    ‖phi (del W fun k => if k = 2 then insert w (X k) else X k) β T 2 (cP u v) - phi (del W X) β T 2 (cP u v)‖
      ≤ S β 2 * arc (near (2 * Real.pi) (W 2 w a) / 2) := by
  set X' : ℕ → Finset V := fun k => if k = 2 then insert w (X k) else X k with hX'
  have hM := del_model h X
  set B := bk β T 2 (cP u v) with hB
  have hW1 : del W X 1 = del W X' 1 := by funext a b; simp [del, hX']
  have hd : phi (del W X') β T 2 (cP u v) - phi (del W X) β T 2 (cP u v)
      = phi (del W X') β T 1 (cD (phase (del W X' 2)) (B - cD (csum (del W X 2 w) w univ) B)) := by
    have e : ∀ Y, phi (del W Y) β T 2 (cP u v) = phi (del W Y) β T 1 (cD (phase (del W Y 2)) B) := fun _ => rfl
    have e3 : cD (phase (del W X 2)) B = cD (phase (del W X' 2)) (cD (csum (del W X 2 w) w univ) B) := by
      ext x y
      rw [cD_apply, cD_apply, cD_apply, phase_del h X X' 2 w (by simp [hX']), phase_del h X X' 2 w (by simp [hX']), ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [e, e, phi_congrW (W := del W X) (W' := del W X') 1 (fun i h1 h2 => by obtain rfl : i = 1 := by omega
                                                                              exact hW1), ← phi_sub, cD_sub, e3]
  have e : cD (csum (del W X 2 w) w univ) B = cD (csum (del W X 2 w) w {a}) B := by
    ext x y; rw [cD_apply, cD_apply]
    by_cases hz : B x y = 0
    · rw [hz, mul_zero, mul_zero]
    · have hxy : ∀ b, b ∉ ball Adj u v 0 → x b = y b := fun b hb' => by
        by_contra hne; exact hz ((triv_deph (triv_cM (triv_cP hb') _) _).1 x y hne)
      have hs : csum (del W X 2 w) w univ y - csum (del W X 2 w) w univ x = csum (del W X 2 w) w {a} y - csum (del W X 2 w) w {a} x := by
        simp only [csum, ← Finset.sum_sub_distrib]
        symm; refine Finset.sum_subset (subset_univ _) fun b _ hb' => ?_
        by_cases hbb : b ∈ ball Adj u v 0
        · have : del W X 2 w b = 0 := by
            by_contra hne; exact hb' (by simpa using hu b hbb (hM.adj _ _ _ hne))
          rw [this]; ring
        · rw [hxy b hbb, hxy w hw]; ring
      congr 3; exact_mod_cast hs
  rw [hd]
  refine (norm_phi _ _).trans ((norm_cD _ _).trans ?_)
  rw [e]
  obtain ⟨z, hz, ψ, h2, h3⟩ := csum_arc (del W X 2 w) w {a}
  refine (last_mixer (a := a) β T _ ψ z _ hz h2 h3 (fun x y hx hy => by simp [csum, hx, hy]) (triv_cP hw)).trans (le_of_eq ?_)
  rw [Finset.sum_singleton]; congr 3; simp [del, hwX, haX]

/-- **Corollary 11, deletion rule.** -/
theorem deletion_last_mixer (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a) (γ : ℕ → ℝ) (R : Finset V)
    (hR : ∀ w ∈ R, w ∉ ball Adj u v 0) :
    ‖cutProb (del (unitW Adj γ) fun k => if 1 < k then R else ∅) β T (fun _ => ∅) 2 u v - cutProb (unitW Adj γ) β T (fun _ => ∅) 2 u v‖
      ≤ ∑ w ∈ R, del2 Adj u v β γ w := by
  have h := unit_model γ hsym hirr
  have hc : ∀ R : Finset V, phi (del (unitW Adj γ) fun k => if 1 < k then R else ∅) β T 2 (cP u v) = phi (del (unitW Adj γ) fun k => if k = 2 then R else ∅) β T 2 (cP u v) := fun R =>
    phi_congrW 2 (fun k h1 h2 => by
      funext a b; simp only [del, show (1 < k) ↔ k = 2 by omega]) _
  rw [cutProb_eq, cutProb_eq, add_sub_add_right_eq_sub, hc]
  induction R using Finset.induction_on with
  | empty =>
    have : (del (unitW Adj γ) fun k => if k = 2 then (∅ : Finset V) else ∅) = unitW Adj γ := by funext k a b; simp [del]
    rw [this]; simp
  | insert w R hwR ih =>
    have hw := hR w (mem_insert_self w R)
    have h1 := ih fun a ha => hR a (mem_insert_of_mem ha)
    rw [Finset.sum_insert hwR]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ h1)
    have eX : (fun k => if k = 2 then insert w R else (∅ : Finset V)) = fun k => if k = 2 then insert w ((fun k => if k = 2 then R else (∅ : Finset V)) k) else (fun k => if k = 2 then R else (∅ : Finset V)) k := by
      funext k; by_cases hk : k = 2 <;> simp [hk]
    unfold del2; split
    · rename_i hc
      obtain ⟨a, ha, hwa, hu⟩ := one_link hc
      have haR : a ∉ R := fun hh => hR a (mem_insert_of_mem hh) ha
      rw [eX]
      refine (one_deletion_last h (fun k => if k = 2 then R else ∅) a w hw (by simpa using hwR) (by simpa using haR) hu).trans (le_of_eq ?_)
      rw [show unitW Adj γ 2 w a = γ 2 by simp [unitW, hwa], arc, min_eq_right (by linarith [near_half _ (γ 2) Real.two_pi_pos]), sin_near_two_pi, S, abs_mul]
    · have := one_deletion (β := β) (T := T) (p := 2) h (fun k => if k = 2 then R else ∅) (fun k => if k = 2 then insert w R else ∅) w 1 2 (by omega) le_rfl
        (by simp) (fun j hj => by simp [hj]) le_rfl hw
      rw [ite_eq_left (by omega)] at this
      refine this.trans (le_of_eq ?_)
      rw [delc, Nk, ite_eq_right (by omega), sum_near, arc]; simp only [inner, Nat.sub_self]; congr 2; ring

/-! ### Corollary 12 -/
lemma cutProb_le (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (T : ℕ → Finset V) (p : ℕ) (u v : V) : ‖cutProb W β T (fun _ => ∅) p u v - 1/2‖ ≤ 1/2 := by
  rw [cutProb_eq, add_sub_cancel_right]; exact (norm_phi _ _).trans (norm_cP u v)
lemma star_ev (A : Op V) : star (ev A) = ev (star A) := by
  simp only [ev, star_div₀, star_sum, star_pow, Matrix.star_apply]; rw [Finset.sum_comm]; simp
lemma star_phi (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (T : ℕ → Finset V) (k : ℕ) (A : Op V) : star (phi W β T k A) = phi W β T k (star A) := by
  induction k generalizing A with
  | zero => exact star_ev A
  | succ k ih => rw [phi, ih, phi, step, step, bk, bk, star_cD, star_deph, star_cM]
/-- the cut probability is a real number in `[0, 1]` -/
lemma cutProb_mem (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (T : ℕ → Finset V) (p : ℕ) (u v : V) :
    ∃ r : ℝ, cutProb W β T (fun _ => ∅) p u v = r ∧ 0 ≤ r ∧ r ≤ 1 := by
  have h1 := star_phi W β T p (cP u v)
  rw [star_cP, RCLike.star_def, Complex.conj_eq_iff_real] at h1
  obtain ⟨r, hr⟩ := h1
  have h2 := cutProb_le W β T p u v
  have e : cutProb W β T (fun _ => ∅) p u v = ((r + 1/2 : ℝ) : ℂ) := by rw [cutProb_eq, hr]; push_cast; ring
  rw [e, show (((r + 1/2 : ℝ) : ℂ) - 1/2) = ((r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le] at h2
  exact ⟨_, e, by linarith [h2.1], by linarith [h2.2]⟩

/-- **Corollary 12.** `E` is the set of edges `e = (u, v)`. For every edge, the rule gives the weights `W' e` and the measurements `T' e`,
and `b e` is an error bound for this edge, for example from Theorem 8, 14 or 15. -/
theorem cut_fraction (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (p : ℕ) (E : Finset (V × V)) (W' : V × V → ℕ → V → V → ℝ) (T' : V × V → ℕ → Finset V) (b : V × V → ℝ)
    (hb : ∀ e ∈ E, ‖cutProb (W' e) β (T' e) (fun _ => ∅) p e.1 e.2 - cutProb W β (fun _ => ∅) (fun _ => ∅) p e.1 e.2‖ ≤ b e) :
    ‖(∑ e ∈ E, cutProb (W' e) β (T' e) (fun _ => ∅) p e.1 e.2) / #E - (∑ e ∈ E, cutProb W β (fun _ => ∅) (fun _ => ∅) p e.1 e.2) / #E‖
      ≤ (∑ e ∈ E, min 1 (b e)) / #E := by
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => le_min ?_ (hb e he))) (Nat.cast_nonneg _)
  obtain ⟨r, hr, h0, h1⟩ := cutProb_mem (W' e) β (T' e) p e.1 e.2
  obtain ⟨s, hs, h2, h3⟩ := cutProb_mem W β (fun _ => ∅) p e.1 e.2
  rw [hr, hs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-! ### Eq. (3): readout errors -/
/-- flip the bits of all nodes of `F` -/
def flipS (F : Finset V) (x : V → Bool) : V → Bool := fun a => if a ∈ F then !x a else x a
/-- every bit of `R` is flipped independently with probability `q` -/
def flipCh (q : ℝ) (R : Finset V) (A : Op V) : Op V := fun x y =>
  ∑ F ∈ R.powerset, ((q ^ #F * (1 - q) ^ (#R - #F) : ℝ) : ℂ) * A (flipS F x) (flipS F y)
/-- cut probability at `p = 2` when the nodes of `R` are measured after mixer 1 and every outcome is read wrongly with probability `q` -/
def cutProbRead (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (q : ℝ) (R : Finset V) (u v : V) : ℂ :=
  trace (mixer (β 2) * (cost (phase (W 2)) * flipCh q R (rho W β (fun _ => ∅) (fun k => if k = 1 then R else ∅) 1) * star (cost (phase (W 2)))) * star (mixer (β 2)) * cutP u v)

lemma sum_powerset_ins {w : V} {R : Finset V} (hw : w ∉ R) (f : Finset V → ℂ) :
    ∑ F ∈ (insert w R).powerset, f F = ∑ F ∈ R.powerset, f F + ∑ F ∈ R.powerset, f (insert w F) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · intro F hF G hG hFG
    have h1 : w ∉ F := fun h => hw (mem_powerset.mp hF h)
    have h2 : w ∉ G := fun h => hw (mem_powerset.mp hG h)
    rw [← Finset.erase_insert h1, hFG, Finset.erase_insert h2]
  · rw [Finset.disjoint_left]; intro F hF hG
    obtain ⟨G, _, rfl⟩ := mem_image.mp hG
    exact hw (mem_powerset.mp hF (mem_insert_self w G))
lemma flipCh_insert (q : ℝ) {w : V} {R : Finset V} (hw : w ∉ R) (A : Op V) :
    flipCh q (insert w R) A = ((1 - q : ℝ) : ℂ) • flipCh q R A + (q : ℂ) • cX w (flipCh q R A) := by
  ext x y
  simp only [flipCh, sum_powerset_ins hw, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, cX, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun F hF => ?_
    have h1 : #F ≤ #R := Finset.card_le_card (mem_powerset.mp hF)
    rw [Finset.card_insert_of_notMem hw, show #R + 1 - #F = (#R - #F) + 1 by omega, pow_succ]; push_cast; ring
  · refine Finset.sum_congr rfl fun F hF => ?_
    have hwF : w ∉ F := fun h => hw (mem_powerset.mp hF h)
    have e : ∀ z : V → Bool, flipS (insert w F) z = flipS F (flip w z) := fun z => by
      ext a; by_cases ha : a = w
      · subst ha; simp [flipS, hwF]
      · simp [flipS, ha]
    rw [Finset.card_insert_of_notMem hwF, Finset.card_insert_of_notMem hw, show #R + 1 - (#F + 1) = #R - #F by omega, e, e, pow_succ]; push_cast; ring
lemma flipCh_empty (q : ℝ) (A : Op V) : flipCh q ∅ A = A := by
  have : ∀ x : V → Bool, flipS ∅ x = x := fun x => by ext a; simp [flipS]
  ext x y; simp [flipCh, this]
lemma cX_comm (a b : V) (A : Op V) : cX a (cX b A) = cX b (cX a A) := by
  have hf : ∀ x : V → Bool, flip b (flip a x) = flip a (flip b x) := fun x => by
    ext c; by_cases h1 : c = a <;> by_cases h2 : c = b <;> simp_all [flip, Function.update]
  ext x y; simp only [cX, hf]
lemma cX_lin (a : V) (c d : ℂ) (A B : Op V) : cX a (c • A + d • B) = c • cX a A + d • cX a B := by ext x y; simp [cX]
lemma flipCh_cX (q : ℝ) (R : Finset V) (a : V) (A : Op V) : flipCh q R (cX a A) = cX a (flipCh q R A) := by
  induction R using Finset.induction_on with
  | empty => rw [flipCh_empty, flipCh_empty]
  | insert w R hw ih => rw [flipCh_insert q hw, flipCh_insert q hw, ih, cX_lin, cX_comm]
lemma flipCh_sub (q : ℝ) (R : Finset V) (A B : Op V) : flipCh q R (A - B) = flipCh q R A - flipCh q R B := by
  ext x y; simp only [flipCh, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
lemma norm_mix {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (A B : Op V) : ‖((1 - q : ℝ) : ℂ) • A + (q : ℂ) • B‖ ≤ (1 - q) * ‖A‖ + q * ‖B‖ := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
lemma norm_flipCh {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (R : Finset V) (A : Op V) : ‖flipCh q R A‖ ≤ ‖A‖ := by
  induction R using Finset.induction_on with
  | empty => rw [flipCh_empty]
  | insert w R hw ih =>
    rw [flipCh_insert q hw]
    have := norm_mix h0 h1 (flipCh q R A) (cX w (flipCh q R A))
    nlinarith [norm_cX w (flipCh q R A)]
lemma flipCh_diff {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (R : Finset V) (A : Op V) : ‖flipCh q R A - A‖ ≤ q * ∑ w ∈ R, ‖A - cX w A‖ := by
  induction R using Finset.induction_on with
  | empty => rw [flipCh_empty]; simp
  | insert w R hw ih =>
    have e : flipCh q (insert w R) A - A = (flipCh q R A - A) - (q : ℂ) • flipCh q R (A - cX w A) := by
      rw [flipCh_insert q hw, flipCh_sub, flipCh_cX]; push_cast; module
    rw [e, Finset.sum_insert hw, mul_add, add_comm (q * _)]
    refine (norm_sub_le _ _).trans (add_le_add ih ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (norm_flipCh h0 h1 R _) h0
lemma trace_flipCh (q : ℝ) (R : Finset V) (A B : Op V) : trace (flipCh q R A * B) = trace (A * flipCh q R B) := by
  have h1 : ∀ w (A B : Op V), trace (cX w A * B) = trace (A * cX w B) := fun w A B => by
    rw [cX_eq, cX_eq, mul_assoc, mul_assoc, trace_mul_comm]; simp only [mul_assoc]
  induction R using Finset.induction_on generalizing A B with
  | empty => rw [flipCh_empty, flipCh_empty]
  | insert w R hw ih =>
    rw [flipCh_insert q hw, flipCh_insert q hw, add_mul, mul_add, trace_add, trace_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      trace_smul, trace_smul, trace_smul, trace_smul, ih, h1, ih, flipCh_cX]

/-- **Eq. (3) (readout errors).** `R` is any set of neighbours of the edge. -/
theorem readout_bound (hsym : ∀ a b, Adj a b → Adj b a) (hirr : ∀ a, ¬ Adj a a) (γ : ℕ → ℝ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (R : Finset V)
    (hR : ∀ w ∈ R, w ∉ ball Adj u v 0) :
    ‖cutProbRead (unitW Adj γ) β q R u v - cutProb (unitW Adj γ) β (fun _ => ∅) (fun _ => ∅) 2 u v‖ ≤ q * ∑ w ∈ R, kap2 Adj u v β γ w := by
  have h := unit_model γ hsym hirr
  set W := unitW Adj γ
  set A := step W β (fun _ => ∅) 2 (cutP u v) with hA
  set A' := obs W β (fun _ => ∅) 2 (cP u v) 1 with hA'
  set r := rho W β (fun _ => ∅) (fun k => if k = 1 then R else ∅) 1 with hr
  have eA : A = A' + (1/2 : ℂ) • 1 := by
    have h1 : step W β (fun _ => ∅) 2 (1 : Op V) = 1 := by
      rw [step, bk, deph_empty, cM, mul_one, mixer_star_mul, cD, mul_one, cost_star_mul]
    have : cutP u v = cP u v + (1/2 : ℂ) • 1 := by simp [cP]
    rw [hA, this, step_add, step_smul, h1]; rfl
  have e1 : cutProbRead W β q R u v = trace (flipCh q R r * A) := by
    have := trace_layer (W := W) (β := β) (T := fun _ => ∅) 2 (flipCh q R r) (cutP u v)
    rw [deph_empty] at this; exact this
  have e2 : cutProb W β (fun _ => ∅) (fun _ => ∅) 2 u v = trace (r * A) := by
    rw [← early_measurement (β := β) (T := fun _ => ∅) (u := u) (v := v) (p := 2) h (fun k => if k = 1 then R else ∅) (fun k hk a ha => by
      by_cases hk1 : k = 1
      · subst hk1; simp at ha; simpa using hR a ha
      · simp [hk1] at ha) (by simp), cutProb, rho, trace_deph]
    have hd : deph ((fun k => if k = 1 then R else ∅) (1 + 1)) (cutP u v) = cutP u v := by simp [deph_empty]
    rw [hd]; exact trace_layer (T := fun _ => ∅) 2 _ _
  have hch : flipCh q R A - A = flipCh q R A' - A' := by
    have h1' : flipCh q R (1 : Op V) = 1 := by
      have h2 : ∀ w : V, cX w (1 : Op V) = 1 := fun w => by ext x y; simp [cX, Matrix.one_apply, flip_inj]
      clear hr e1 e2
      induction R using Finset.induction_on with
      | empty => rw [flipCh_empty]
      | insert w R hw ih => rw [flipCh_insert q hw, ih (fun a ha => hR a (mem_insert_of_mem ha)), h2]; push_cast; module
    have h3 : flipCh q R ((1/2 : ℂ) • (1 : Op V)) = (1/2 : ℂ) • 1 := by
      have : flipCh q R ((1/2 : ℂ) • (1 : Op V)) = (1/2 : ℂ) • flipCh q R 1 := by
        ext x y; simp only [flipCh, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, h1']
    have h4 : flipCh q R A = flipCh q R A' + (1/2 : ℂ) • 1 := by
      have := flipCh_sub q R A ((1/2 : ℂ) • 1)
      rw [h3, eA, add_sub_cancel_right] at this; rw [eA, this]; abel
    rw [h4, eA]; abel
  -- the state after layer 1 has trace norm one: go back to `phi`
  have e3 : trace (r * (flipCh q R A' - A')) = phi W β (fun _ => ∅) 1 (deph R (flipCh q R A' - A')) := by
    rw [hr, rho, trace_deph, phi_eq_trace, rho, deph_empty]
    simp only [rho, show ((0 : ℕ) = 1) = False by simp, ite_false, zero_add, ite_true, deph_empty]
  rw [e1, trace_flipCh, e2, ← trace_sub, ← mul_sub, hch, e3]
  refine (norm_phi _ _).trans ((norm_deph _ _).trans ((flipCh_diff h0 h1 R A').trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => ?_) h0)))
  have hZ : deph {w} A' = A' := by
    have hB : deph {w} (bk β (fun _ => ∅) 2 (cP u v)) = bk β (fun _ => ∅) 2 (cP u v) := by
      ext x y; by_cases e : x w = y w
      · simp [deph, e]
      · have := (triv_deph (triv_cM (triv_cP (hR w hw)) (β 2)) ∅).1 x y e
        simp only [deph, e, mem_singleton, forall_eq, ite_false]; exact this.symm
    change deph {w} (cD _ (bk β (fun _ => ∅) 2 (cP u v))) = cD _ (bk β (fun _ => ∅) 2 (cP u v))
    rw [deph_cD, hB]
  have h5 := dz_A1 (β := β) hsym hirr γ (fun _ => ∅) (hR w hw)
  have e5 : A' - cX w A' = (2 : ℂ) • dz w A' := by rw [dz_eq, hZ]; module
  rw [e5, norm_smul]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]; change ‖dz w A'‖ ≤ _ at h5; linarith

/-! ### Theorem 6: the exact decomposition -/
/-- state vector on the qubits `K` after `k` layers with phase functions `θ 1, θ 2, …`, started in `|+…+⟩` -/
def stateV {K : Type*} [Fintype K] [DecidableEq K] (θ : ℕ → (K → Bool) → ℝ) (β : ℕ → ℝ) : ℕ → (K → Bool) → ℂ
  | 0 => fun _ => ((Real.sqrt (2 ^ Fintype.card K))⁻¹ : ℝ)
  | k + 1 => fun x => ∑ y, mixer (β (k+1)) x y * (Complex.exp (Complex.I * θ (k+1) y) * stateV θ β k y)

lemma inv_sqrt_sq (n : ℕ) : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (2 ^ n))⁻¹ : ℝ) = 1 / 2 ^ n := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rw [one_div]

lemma stateV_succ {K : Type*} [Fintype K] [DecidableEq K] (θ : ℕ → (K → Bool) → ℝ) (β : ℕ → ℝ) (k : ℕ) (x : K → Bool) :
    stateV θ β (k+1) x = ∑ y, mixer (β (k+1)) x y * (Complex.exp (Complex.I * θ (k+1) y) * stateV θ β k y) := rfl
lemma stateV_congr {K : Type*} [Fintype K] [DecidableEq K] {θ θ' : ℕ → (K → Bool) → ℝ} (β : ℕ → ℝ) (k : ℕ) (h : ∀ j, 1 ≤ j → j ≤ k → θ j = θ' j) : stateV θ β k = stateV θ' β k := by
  induction k with
  | zero => rfl
  | succ k ih => funext x; rw [stateV_succ, stateV_succ, ih fun j h1 h2 => h j h1 (by omega), h (k+1) (by omega) le_rfl]
/-- without measurements the density matrix is the projector on the state vector -/
lemma rho_pure (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (k : ℕ) (x y : V → Bool) :
    rho W β (fun _ => ∅) (fun _ => ∅) k x y = stateV (fun k => phase (W k)) β k x * star (stateV (fun k => phase (W k)) β k y) := by
  induction k generalizing x y with
  | zero =>
    rw [rho, deph_empty]; simp only [plusState, stateV, RCLike.star_def, Complex.conj_ofReal]; rw [inv_sqrt_sq]
  | succ k ih =>
    rw [rho, deph_empty, deph_empty, stateV_succ, stateV_succ, star_sum, Finset.sum_mul_sum, Matrix.mul_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (cost (phase (W (k+1))) * rho W β (fun _ => ∅) (fun _ => ∅) k * star (cost (phase (W (k+1))))) a b
        = Complex.exp (Complex.I * phase (W (k+1)) a) * rho W β (fun _ => ∅) (fun _ => ∅) k a b * star (Complex.exp (Complex.I * phase (W (k+1)) b)) := by
      rw [cost, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
    rw [e, ih, Matrix.star_apply, star_mul', star_mul']; ring
lemma cutProb_pure (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (p : ℕ) (u v : V) :
    cutProb W β (fun _ => ∅) (fun _ => ∅) p u v = ∑ x : V → Bool, if x u ≠ x v then star (stateV (fun k => phase (W k)) β p x) * stateV (fun k => phase (W k)) β p x else 0 := by
  rw [cutProb, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, cutP, mul_diagonal, rho_pure]; split <;> ring

/-- renaming the qubits -/
lemma stateV_reindex {K K' : Type*} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] (e : K ≃ K') (θ : ℕ → (K' → Bool) → ℝ) (β : ℕ → ℝ) (k : ℕ) (x : K' → Bool) :
    stateV (fun k y => θ k (y ∘ e.symm)) β k (x ∘ e) = stateV θ β k x := by
  induction k generalizing x with
  | zero => simp only [stateV, Fintype.card_congr e]
  | succ k ih =>
    simp only [stateV]
    rw [← Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl Bool))]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h1 : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) y = y ∘ e := by ext a; simp [Equiv.arrowCongr]
    have h2 : (y ∘ e) ∘ e.symm = y := by ext a; simp
    have h3 : mixer (β (k+1)) (x ∘ e) (y ∘ e) = mixer (β (k+1)) x y := by
      simp only [mixer, Function.comp]; exact Equiv.prod_comp e (fun v => mx (β (k+1)) (x v) (y v))
    rw [h1, h2, h3, ih]

section twoParts
variable {A C : Type*} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
lemma sum_join (f : (A ⊕ C → Bool) → ℂ) : ∑ x, f x = ∑ a : A → Bool, ∑ c : C → Bool, f (Sum.elim a c) := by
  rw [← (Equiv.sumArrowEquivProdArrow A C Bool).symm.sum_comp, Fintype.sum_prod_type]; rfl
lemma mixer_join (b : ℝ) (a a' : A → Bool) (c c' : C → Bool) :
    (mixer b : Op (A ⊕ C)) (Sum.elim a c) (Sum.elim a' c') = (mixer b : Op A) a a' * (mixer b : Op C) c c' := by
  simp only [mixer, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
/-- unitary on the part `C` that is left after the second layer -/
def rest (β : ℕ → ℝ) : ℕ → Op C
  | 0 => 1
  | k + 1 => mixer (β (k+2)) * rest β k
lemma rest_unit (β : ℕ → ℝ) (k : ℕ) : star (rest β k : Op C) * rest β k = 1 := by
  induction k with
  | zero => simp [rest]
  | succ k ih => rw [rest, star_mul, mul_assoc, ← mul_assoc (star (mixer (β (k+2)))), mixer_star_mul, one_mul, ih]
/-- phase functions on `A` when `C` has the bits `c'` in layer 1 and `c` in layer 2 -/
def th (θ : ℕ → (A ⊕ C → Bool) → ℝ) (c' c : C → Bool) (k : ℕ) (a : A → Bool) : ℝ := θ k (Sum.elim a (if k = 1 then c' else c))

lemma reorder4 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] (F : ι₁ → ι₂ → ι₃ → ι₄ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ b, ∑ d, ∑ a, F a b c d := by
  rw [Finset.sum_comm]
  trans ∑ b, ∑ c, ∑ a, ∑ d, F a b c d
  · exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm

lemma layers (θ : ℕ → (A ⊕ C → Bool) → ℝ) (β : ℕ → ℝ) (h3 : ∀ k, 3 ≤ k → ∀ a c c', θ k (Sum.elim a c) = θ k (Sum.elim a c')) (k : ℕ) (a : A → Bool) (c : C → Bool) :
    stateV θ β (k+1) (Sum.elim a c) = ∑ c1, rest β k c c1 * ∑ c', mixer (β 1) c1 c' * ((((Real.sqrt (2 ^ Fintype.card C))⁻¹ : ℝ) : ℂ) * stateV (th θ c' c1) β (k+1) a) := by
  set r : ℂ := (((Real.sqrt (2 ^ Fintype.card C))⁻¹ : ℝ) : ℂ) with hr0
  induction k generalizing a c with
  | zero =>
    have e : ∀ f : (C → Bool) → ℂ, ∑ c1, rest β 0 c c1 * f c1 = f c := fun f => by simp [rest, Matrix.one_apply]
    rw [e, stateV_succ, sum_join, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [stateV_succ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [mixer_join, show th θ c' c (0+1) a' = θ (0+1) (Sum.elim a' c') by simp [th]]
    have : (((Real.sqrt (2 ^ Fintype.card (A ⊕ C)))⁻¹ : ℝ) : ℂ) = r * ((Real.sqrt (2 ^ Fintype.card A))⁻¹ : ℝ) := by
      rw [hr0, ← Complex.ofReal_mul, Fintype.card_sum, pow_add, Real.sqrt_mul (by positivity), mul_inv, mul_comm]
    simp only [stateV, zero_add]; rw [this]; ring
  | succ k ih =>
    -- the phase can be evaluated at `c1`
    have e1 : ∀ a' c'' c1 c', Complex.exp (Complex.I * θ (k+1+1) (Sum.elim a' c'')) * rest β k c'' c1 = Complex.exp (Complex.I * th θ c' c1 (k+1+1) a') * rest β k c'' c1 := fun a' c'' c1 c' => by
      rw [th, ite_eq_right (by omega)]
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        by_cases h : c'' = c1
        · rw [h]
        · simp [rest, Matrix.one_apply, h]
      · rw [h3 _ (by omega) a' c'' c1]
    set F : (A → Bool) → (C → Bool) → (C → Bool) → (C → Bool) → ℂ := fun a' c'' c1 c' =>
      mixer (β (k+1+1)) a a' * mixer (β (k+1+1)) c c'' * (Complex.exp (Complex.I * th θ c' c1 (k+1+1) a') * rest β k c'' c1) * (mixer (β 1) c1 c' * (r * stateV (th θ c' c1) β (k+1) a')) with hF
    have L : stateV θ β (k+1+1) (Sum.elim a c) = ∑ a', ∑ c'', ∑ c1, ∑ c', F a' c'' c1 c' := by
      rw [stateV_succ, sum_join]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun c'' _ => ?_
      rw [ih, mixer_join, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ => ?_
      simp only [hF]; rw [← e1 a' c'' c1 c']; ring
    rw [L, reorder4]
    refine Finset.sum_congr rfl fun c1 _ => ?_
    have e2 : rest β (k+1) c c1 = ∑ c'', mixer (β (k+1+1)) c c'' * rest β k c'' c1 := by rw [rest, Matrix.mul_apply]
    rw [e2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c'' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [stateV_succ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [hF]; ring

lemma iso_sum {D : Type*} [Fintype D] [DecidableEq D] (U : Op D) (hU : star U * U = 1) (f g : (D → Bool) → ℂ) :
    ∑ c, star (∑ d, U c d * f d) * (∑ d, U c d * g d) = ∑ d, star (f d) * g d := by
  have e : ∀ d d', ∑ c, star (U c d) * U c d' = if d = d' then 1 else 0 := fun d d' => by
    have := congrFun (congrFun hU d) d'
    rw [Matrix.mul_apply] at this; simpa [Matrix.star_apply, Matrix.one_apply] using this
  simp only [star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  have : ∀ d', ∑ c, star (U c d) * star (f d) * (U c d' * g d') = (if d = d' then 1 else 0) * (star (f d) * g d') := fun d' => by
    rw [← e, Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => by ring
  rw [Finset.sum_congr rfl fun d' _ => this d']; simp
end twoParts

section threeParts
variable {A B D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
/-- the weight `a_{xy}` of the paper -/
def amp (b : ℝ) (x y : Bool) : ℂ := ((Real.sqrt 2)⁻¹ : ℝ) * mx b x y

/-- Theorem 6 for qubits `A` (kept), `B` (truncated) and `D` (shell and all other nodes) -/
lemma split_sum (θ : ℕ → (A ⊕ (B ⊕ D) → Bool) → ℝ) (β : ℕ → ℝ) (h2 : ∀ a x s s', θ 2 (Sum.elim a (Sum.elim x s)) = θ 2 (Sum.elim a (Sum.elim x s')))
    (h3 : ∀ k, 3 ≤ k → ∀ a c c', θ k (Sum.elim a c) = θ k (Sum.elim a c')) (p : ℕ) (hp : 1 ≤ p) (f : (A → Bool) → ℂ) (s0 : D → Bool) :
    ∑ a, ∑ c, f a * (star (stateV θ β p (Sum.elim a c)) * stateV θ β p (Sum.elim a c))
      = 1 / 2 ^ Fintype.card D * ∑ s : D → Bool, ∑ x : B → Bool, ∑ y' : B → Bool, ∑ y : B → Bool, (∏ w, star (amp (β 1) (x w) (y' w)) * amp (β 1) (x w) (y w)) *
        ∑ a, f a * (star (stateV (th θ (Sum.elim y' s) (Sum.elim x s0)) β p a) * stateV (th θ (Sum.elim y s) (Sum.elim x s0)) β p a) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  set r : ℂ := (((Real.sqrt (2 ^ Fintype.card (B ⊕ D)))⁻¹ : ℝ) : ℂ) with hr0
  have hr : star r * r = 1 / 2 ^ Fintype.card D * (1 / 2 ^ Fintype.card B) := by
    rw [hr0, RCLike.star_def, Complex.conj_ofReal, inv_sqrt_sq, Fintype.card_sum, pow_add]; field_simp
  -- the second-layer bits of `D` do not matter
  have hth : ∀ c' x s, stateV (th θ c' (Sum.elim x s)) β (k+1) = stateV (th θ c' (Sum.elim x s0)) β (k+1) := fun c' x s => by
    refine stateV_congr β _ fun j h1 _ => ?_
    funext a; simp only [th]
    by_cases hj : j = 1
    · simp [hj]
    · simp only [hj, ite_false]
      rcases Nat.lt_or_ge j 3 with h | h
      · obtain rfl : j = 2 := by omega
        exact h2 _ _ _ _
      · exact h3 j h _ _ _
  set Φ : (D → Bool) → (B → Bool) → (B → Bool) → (A → Bool) → ℂ := fun s y x a => stateV (th θ (Sum.elim y s) (Sum.elim x s0)) β (k+1) a with hΦ
  have key : ∀ a, ∑ c, star (stateV θ β (k+1) (Sum.elim a c)) * stateV θ β (k+1) (Sum.elim a c)
      = ∑ s, ∑ x, ∑ y', ∑ y, (star r * r) * (star (mixer (β 1) x y') * mixer (β 1) x y) * (star (Φ s y' x a) * Φ s y x a) := fun a => by
    simp only [layers θ β h3, ← hr0]
    rw [iso_sum _ (rest_unit β k), sum_join, Finset.sum_comm (s := (univ : Finset (D → Bool)))]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ∀ s1 : D → Bool, ∑ c', mixer (β 1) (Sum.elim x s1) c' * (r * stateV (th θ c' (Sum.elim x s1)) β (k+1) a)
        = ∑ s, mixer (β 1) s1 s * ∑ y, mixer (β 1) x y * (r * Φ s y x a) := fun s1 => by
      rw [sum_join, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mixer_join, hth]; ring
    simp only [e]
    rw [iso_sum _ (mixer_star_mul (β 1))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [star_mul']; ring
  have hamp : ∀ x y y' : B → Bool, ∏ w, star (amp (β 1) (x w) (y' w)) * amp (β 1) (x w) (y w) = 1 / 2 ^ Fintype.card B * (star (mixer (β 1) x y') * mixer (β 1) x y) := fun x y y' => by
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; rw [one_div]
    have h1 : ∀ w, star (amp (β 1) (x w) (y' w)) * amp (β 1) (x w) (y w) = 1 / 2 * (star (mx (β 1) (x w) (y' w)) * mx (β 1) (x w) (y w)) := fun w => by
      rw [amp, amp, star_mul', ← h2, RCLike.star_def, Complex.conj_ofReal]; ring
    simp only [h1, Finset.prod_mul_distrib, mixer, star_prod]
    simp [Finset.prod_const]
  simp only [← Finset.mul_sum, key, hamp]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hr]; ring
end threeParts

/-! The decomposition for the light cone -/
/-- replacing weights of links that do not touch `L_{p-k}` in layer `k` changes nothing -/
lemma cutProb_local (h : Model W Adj) {W' : ℕ → V → V → ℝ} (hs' : ∀ k a b, W' k a b = W' k b a)
    (hag : ∀ k, 1 ≤ k → k ≤ p → ∀ a b, a ∈ ball Adj u v (p - k) → W' k a b = W k a b) (T : ℕ → Finset V) :
    cutProb W' β T (fun _ => ∅) p u v = cutProb W β T (fun _ => ∅) p u v := by
  rw [cutProb_eq, cutProb_eq]; congr 1
  have key : ∀ i, i ≤ p → obs W' β T p (cP u v) i = obs W β T p (cP u v) i := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [obs, obs, ih (by omega)]
      set B := bk β T (p - i) (obs W β T p (cP u v) i) with hB
      have hT : ∀ a, a ∉ ball Adj u v i → Triv a B := fun a ha => triv_deph (triv_cM (support h.symm h.loop h.adj (fun a ha => triv_cP ha) i a ha) _) _
      change cD _ B = cD _ B
      ext x y; rw [cD_apply, cD_apply]
      by_cases hz : B x y = 0
      · rw [hz, mul_zero, mul_zero]
      · have hxy : ∀ a, a ∉ ball Adj u v i → x a = y a := fun a ha => by by_contra hne; exact hz ((hT a ha).1 x y hne)
        have e : phase (W' (p - i)) y - phase (W' (p - i)) x = phase (W (p - i)) y - phase (W (p - i)) x := by
          simp only [phase, ← sub_div, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hag' := hag (p - i) (by omega) (by omega)
          rw [show p - (p - i) = i by omega] at hag'
          by_cases ha : a ∈ ball Adj u v i
          · rw [hag' a b ha]
          · by_cases hb : b ∈ ball Adj u v i
            · rw [hs' _ a b, h.symm _ a b, hag' b a hb]
            · rw [hxy a ha, hxy b hb]; simp
        congr 3; exact_mod_cast e
  rw [← phi_obs (W := W') (β := β) (T := T) (P := cP u v) p le_rfl, ← phi_obs (W := W) (β := β) (T := T) (P := cP u v) p le_rfl, key p le_rfl, Nat.sub_self]; rfl

lemma phase_congr {w : V → V → ℝ} {x y : V → Bool} (h : ∀ a b, w a b ≠ 0 → x a = y a ∧ x b = y b) : phase w x = phase w y := by
  simp only [phase]; congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hw : w a b = 0
  · simp [hw]
  · rw [(h a b hw).1, (h a b hw).2]

/-- a configuration of all nodes: `a` on `K`, `y` on `R`, `s` on `S`, and 0 elsewhere -/
def cfg (K R S : Finset V) (a : K → Bool) (y : R → Bool) (s : S → Bool) : V → Bool := fun v =>
  if h : v ∈ K then a ⟨v, h⟩ else if h : v ∈ R then y ⟨v, h⟩ else if h : v ∈ S then s ⟨v, h⟩ else false
/-- the state `Φ_s(y, x)` of the qubits `K`: in layer 1 the truncated nodes have the bits `y` and the shell the bits `s`, in layer 2 the
truncated nodes have the bits `x` -/
def Phi (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (p : ℕ) (K R S : Finset V) (s : S → Bool) (y x : R → Bool) : (K → Bool) → ℂ :=
  stateV (fun k a => phase (W k) (cfg K R S a (if k = 1 then y else x) s)) β p

set_option maxHeartbeats 1000000 in
/-- the decomposition for disjoint sets `K` (kept), `R` (truncated), `Q` (shell) that contain all links that matter -/
lemma split_sets (K R Q : Finset V) (hKR : ∀ b ∈ R, b ∉ K) (hQ : ∀ b ∈ Q, b ∉ K ∧ b ∉ R) {W' : ℕ → V → V → ℝ} (hs' : ∀ k a b, W' k a b = W' k b a) (hp : 1 ≤ p)
    (h1 : ∀ a b, W' 1 a b ≠ 0 → a ∈ K ∨ a ∈ R ∨ a ∈ Q) (h2 : ∀ a b, W' 2 a b ≠ 0 → a ∈ K ∨ a ∈ R) (h3 : ∀ k, 3 ≤ k → ∀ a b, W' k a b ≠ 0 → a ∈ K) (hu : u ∈ K) (hv : v ∈ K) :
    (∑ x : V → Bool, if x u ≠ x v then star (stateV (fun k => phase (W' k)) β p x) * stateV (fun k => phase (W' k)) β p x else 0) = 1 / 2 ^ #Q * ∑ s, ∑ x : R → Bool, ∑ y' : R → Bool, ∑ y : R → Bool,
      (∏ w, star (amp (β 1) (x w) (y' w)) * amp (β 1) (x w) (y w)) * ∑ a : K → Bool, if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then
        star (Phi W' β p K R Q s y' x a) * Phi W' β p K R Q s y x a else 0 := by
  obtain ⟨O, hO⟩ : ∃ O : Finset V, ∀ b, b ∈ O ↔ ¬ (b ∈ K ∨ b ∈ R ∨ b ∈ Q) := ⟨univ.filter fun b => ¬ (b ∈ K ∨ b ∈ R ∨ b ∈ Q), fun b => by simp⟩
  obtain ⟨e, vK, vR, vS⟩ : ∃ e : K ⊕ (R ⊕ (Q ⊕ O)) ≃ V, (∀ b, e (Sum.inl b) = b) ∧ (∀ b, e (Sum.inr (Sum.inl b)) = b) ∧ (∀ b, e (Sum.inr (Sum.inr (Sum.inl b))) = b) := by
    let i : K ⊕ (R ⊕ (Q ⊕ O)) → V := Sum.elim Subtype.val (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val))
    have hi : Function.Bijective i := by
      constructor
      · rintro (⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩) hab <;> simp only [i, Sum.elim_inl, Sum.elim_inr] at hab <;> subst hab <;>
          first
          | rfl
          | (exfalso; have g1 := hKR a; have g2 := hQ a; have g3 := hO a; tauto)
      · intro a
        by_cases a1 : a ∈ K
        · exact ⟨Sum.inl ⟨a, a1⟩, rfl⟩
        · by_cases a2 : a ∈ R
          · exact ⟨Sum.inr (Sum.inl ⟨a, a2⟩), rfl⟩
          · by_cases a3 : a ∈ Q
            · exact ⟨Sum.inr (Sum.inr (Sum.inl ⟨a, a3⟩)), rfl⟩
            · exact ⟨Sum.inr (Sum.inr (Sum.inr ⟨a, (hO a).mpr (by tauto)⟩)), rfl⟩
    exact ⟨Equiv.ofBijective i hi, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → (K ⊕ (R ⊕ (Q ⊕ O)) → Bool) → ℝ, ∀ k z, θ k z = phase (W' k) (z ∘ e.symm) := ⟨_, fun _ _ => rfl⟩
  have wK : ∀ (a : K → Bool) (c : R ⊕ (Q ⊕ O) → Bool) (b : V) (hb : b ∈ K), (Sum.elim a c ∘ e.symm) b = a ⟨b, hb⟩ := fun a c b hb => by
    have : e.symm b = Sum.inl ⟨b, hb⟩ := by rw [Equiv.symm_apply_eq, vK]
    simp [this]
  have wR : ∀ (a : K → Bool) (y : R → Bool) (c : Q ⊕ O → Bool) (b : V) (hb : b ∈ R), (Sum.elim a (Sum.elim y c) ∘ e.symm) b = y ⟨b, hb⟩ := fun a y c b hb => by
    have : e.symm b = Sum.inr (Sum.inl ⟨b, hb⟩) := by rw [Equiv.symm_apply_eq, vR]
    simp [this]
  have wS : ∀ (a : K → Bool) (y : R → Bool) (s : Q → Bool) (o : O → Bool) (b : V) (hb : b ∈ Q), (Sum.elim a (Sum.elim y (Sum.elim s o)) ∘ e.symm) b = s ⟨b, hb⟩ := fun a y s o b hb => by
    have : e.symm b = Sum.inr (Sum.inr (Sum.inl ⟨b, hb⟩)) := by rw [Equiv.symm_apply_eq, vS]
    simp [this]
  have both : ∀ {k a b}, W' k a b ≠ 0 → W' k b a ≠ 0 := fun {k a b} hh => by rwa [hs']
  -- phases in the three kinds of layers
  have p1 : ∀ a y s o, θ 1 (Sum.elim a (Sum.elim y (Sum.elim s o))) = phase (W' 1) (cfg K R Q a y s) := fun a y s o => by
    have : ∀ b, (b ∈ K ∨ b ∈ R ∨ b ∈ Q) → (Sum.elim a (Sum.elim y (Sum.elim s o)) ∘ e.symm) b = cfg K R Q a y s b := by
      rintro b (hb | hb | hb)
      · rw [wK _ _ b hb]; simp [cfg, hb]
      · rw [wR _ _ _ b hb]; simp [cfg, hb, hKR b hb]
      · rw [wS _ _ _ _ b hb]; simp [cfg, hb, (hQ b hb).1, (hQ b hb).2]
    rw [hθ]; exact phase_congr fun c d hcd => ⟨this c (h1 c d hcd), this d (h1 d c (both hcd))⟩
  have p2 : ∀ a x c s, θ 2 (Sum.elim a (Sum.elim x c)) = phase (W' 2) (cfg K R Q a x s) := fun a x c s => by
    have : ∀ b, (b ∈ K ∨ b ∈ R) → (Sum.elim a (Sum.elim x c) ∘ e.symm) b = cfg K R Q a x s b := by
      rintro b (hb | hb)
      · rw [wK _ _ b hb]; simp [cfg, hb]
      · rw [wR _ _ _ b hb]; simp [cfg, hb, hKR b hb]
    rw [hθ]; exact phase_congr fun c d hcd => ⟨this c (h2 c d hcd), this d (h2 d c (both hcd))⟩
  have p3 : ∀ k, 3 ≤ k → ∀ a c x s, θ k (Sum.elim a c) = phase (W' k) (cfg K R Q a x s) := fun k hk a c x s => by
    have : ∀ b, b ∈ K → (Sum.elim a c ∘ e.symm) b = cfg K R Q a x s b := fun b hb => by rw [wK _ _ b hb]; simp [cfg, hb]
    rw [hθ]; exact phase_congr fun c d hcd => ⟨this c (h3 k hk c d hcd), this d (h3 k hk d c (both hcd))⟩
  -- rename the qubits
  have e1 : ∀ z : K ⊕ (R ⊕ (Q ⊕ O)) → Bool, stateV (fun k => phase (W' k)) β p (z ∘ e.symm) = stateV θ β p z := fun z => by
    have h5 := stateV_reindex e (fun k => phase (W' k)) β p (z ∘ e.symm)
    have h6 : (z ∘ e.symm) ∘ e = z := by ext j; simp
    have h7 : θ = fun k y => phase (W' k) (y ∘ e.symm) := by funext k y; exact hθ k y
    rw [← h5, h6, h7]
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  have e2 : ∀ z : K ⊕ (R ⊕ (Q ⊕ O)) → Bool, (Equiv.arrowCongr e (Equiv.refl Bool)) z = z ∘ e.symm := fun z => by ext a; simp [Equiv.arrowCongr]
  obtain ⟨s0, hs0⟩ : ∃ s0 : Q ⊕ O → Bool, s0 = fun _ => false := ⟨_, rfl⟩
  have hfin := split_sum θ β (fun a x s s' => by rw [p2 a x s (fun _ => false), p2 a x s' (fun _ => false)])
    (fun k hk a c c' => by rw [p3 k hk a c (fun _ => false) (fun _ => false), p3 k hk a c' (fun _ => false) (fun _ => false)])
    p hp (fun a => if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then 1 else 0) s0
  have e3 : (∑ z, if (Equiv.arrowCongr e (Equiv.refl Bool)) z u ≠ (Equiv.arrowCongr e (Equiv.refl Bool)) z v then
        star (stateV (fun k => phase (W' k)) β p ((Equiv.arrowCongr e (Equiv.refl Bool)) z)) * stateV (fun k => phase (W' k)) β p ((Equiv.arrowCongr e (Equiv.refl Bool)) z) else 0)
      = ∑ a : K → Bool, ∑ c, (if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then (1 : ℂ) else 0) * (star (stateV θ β p (Sum.elim a c)) * stateV θ β p (Sum.elim a c)) := by
    rw [sum_join]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [e2, e1, wK _ _ u hu, wK _ _ v hv]; split <;> simp
  rw [e3, hfin, sum_join]
  -- the states do not depend on the bits of the rest
  have e4 : ∀ y s o x, stateV (th θ (Sum.elim y (Sum.elim s o)) (Sum.elim x s0)) β p = Phi W' β p K R Q s y x := fun y s o x => by
    refine stateV_congr β p fun k hk1 _ => ?_
    funext a; simp only [th]
    by_cases hk : k = 1
    · subst hk; simp only [ite_true]; exact p1 a y s o
    · simp only [hk, ite_false]
      rcases Nat.lt_or_ge k 3 with hk3 | hk3
      · obtain rfl : k = 2 := by omega
        exact p2 a x _ s
      · exact p3 k hk3 a _ x s
  have fin : ∀ G : (Q → Bool) → ℂ, 1 / 2 ^ Fintype.card (Q ⊕ O) * ∑ s : Q → Bool, ∑ _o : O → Bool, G s = 1 / 2 ^ #Q * ∑ s, G s := fun G => by
    have h5 : ∀ s, ∑ _o : O → Bool, G s = 2 ^ Fintype.card O * G s := fun s => by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
    rw [Finset.sum_congr rfl fun s _ => h5 s, ← Finset.mul_sum, ← mul_assoc, Fintype.card_sum, pow_add, Fintype.card_coe Q]
    rw [show (1 : ℂ) / (2 ^ #Q * 2 ^ Fintype.card O) * 2 ^ Fintype.card O = 1 / 2 ^ #Q by field_simp]
  refine Eq.trans ?_ (fin _)
  refine congrArg _ (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_)
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ => ?_
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [e4, e4]; split
  · rw [one_mul]
  · rw [zero_mul]

/-- **Theorem 6, general form**: the weights may be changed on links that do not matter (first condition), as long as only links inside `L_p` are used
in layer 1, inside `K ∪ R` in layer 2 and inside `K` later. -/
theorem split_general (h : Model W Adj) {W' : ℕ → V → V → ℝ} (hs' : ∀ k a b, W' k a b = W' k b a)
    (hag : ∀ k, 1 ≤ k → k ≤ p → ∀ a b, a ∈ ball Adj u v (p - k) → W' k a b = W k a b) (hp : 1 ≤ p) (R : Finset V) (hR : R ⊆ ball Adj u v (p - 1) \ ball Adj u v (p - 2))
    (h1 : ∀ a b, W' 1 a b ≠ 0 → a ∈ ball Adj u v p) (h2 : ∀ a b, W' 2 a b ≠ 0 → a ∈ ball Adj u v (p - 1)) (h3 : ∀ k, 3 ≤ k → ∀ a b, W' k a b ≠ 0 → a ∈ ball Adj u v (p - 1) \ R)
    (hu : u ∈ ball Adj u v (p - 1) \ R) (hv : v ∈ ball Adj u v (p - 1) \ R) :
    cutProb W β (fun _ => ∅) (fun _ => ∅) p u v = 1 / 2 ^ #(ball Adj u v p \ ball Adj u v (p - 1)) * ∑ s, ∑ x : R → Bool, ∑ y' : R → Bool, ∑ y : R → Bool,
      (∏ w, star (amp (β 1) (x w) (y' w)) * amp (β 1) (x w) (y w)) * ∑ a : ↥(ball Adj u v (p - 1) \ R) → Bool, if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then
        star (Phi W' β p (ball Adj u v (p - 1) \ R) R (ball Adj u v p \ ball Adj u v (p - 1)) s y' x a) * Phi W' β p (ball Adj u v (p - 1) \ R) R (ball Adj u v p \ ball Adj u v (p - 1)) s y x a else 0 := by
  rw [← cutProb_local h hs' hag, cutProb_pure]
  have hR1 : ∀ a ∈ R, a ∈ ball Adj u v (p - 1) := fun a ha => (mem_sdiff.mp (hR ha)).1
  exact split_sets _ R _ (fun b hb hh => (mem_sdiff.mp hh).2 hb) (fun b hb => ⟨fun hh => (mem_sdiff.mp hb).2 (mem_sdiff.mp hh).1, fun hh => (mem_sdiff.mp hb).2 (hR1 b hh)⟩) hs' hp
    (fun a b hab => by have := h1 a b hab; simp only [mem_sdiff]; tauto) (fun a b hab => by have := h2 a b hab; simp only [mem_sdiff]; tauto) h3 hu hv

/-- the links used in Theorem 6: all links of `G[L_p]` in layer 1, links of `G[K]` and between `K` and `R` in layer 2, links of `G[K]` later -/
def W6 (W : ℕ → V → V → ℝ) (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p : ℕ) (R : Finset V) (k : ℕ) (a b : V) : ℝ :=
  if k = 1 then (if a ∈ ball Adj u v p ∧ b ∈ ball Adj u v p then W k a b else 0)
  else if k = 2 then (if a ∈ ball Adj u v (p - 1) ∧ b ∈ ball Adj u v (p - 1) ∧ ¬ (a ∈ R ∧ b ∈ R) then W k a b else 0)
  else (if a ∈ ball Adj u v (p - 1) \ R ∧ b ∈ ball Adj u v (p - 1) \ R then W k a b else 0)

lemma ball_nb (h : Model W Adj) {a b : V} {k r : ℕ} (ha : a ∈ ball Adj u v r) (hW : W k a b ≠ 0) : b ∈ ball Adj u v (r + 1) := by
  simp only [ball, mem_union, mem_filter, mem_univ, true_and]; exact Or.inr ⟨a, ha, h.adjs _ _ (h.adj _ _ _ hW)⟩

/-- **Theorem 6 (exact decomposition).** `R` is any set of nodes at distance `p - 1`, `K = L_{p-1} \ R`, `S = L_p \ L_{p-1}`. -/
theorem exact_decomposition (h : Model W Adj) (hp : 2 ≤ p) (R : Finset V) (hR : R ⊆ ball Adj u v (p - 1) \ ball Adj u v (p - 2))
    (hu : u ∈ ball Adj u v (p - 1) \ R) (hv : v ∈ ball Adj u v (p - 1) \ R) :
    cutProb W β (fun _ => ∅) (fun _ => ∅) p u v = 1 / 2 ^ #(ball Adj u v p \ ball Adj u v (p - 1)) * ∑ s, ∑ x : R → Bool, ∑ y' : R → Bool, ∑ y : R → Bool,
      (∏ w, star (amp (β 1) (x w) (y' w)) * amp (β 1) (x w) (y w)) * ∑ a : ↥(ball Adj u v (p - 1) \ R) → Bool, if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then
        star (Phi (W6 W Adj u v p R) β p (ball Adj u v (p - 1) \ R) R (ball Adj u v p \ ball Adj u v (p - 1)) s y' x a)
          * Phi (W6 W Adj u v p R) β p (ball Adj u v (p - 1) \ R) R (ball Adj u v p \ ball Adj u v (p - 1)) s y x a else 0 := by
  have hnR : ∀ a, a ∈ ball Adj u v (p - 2) → a ∉ R := fun a ha hh => (mem_sdiff.mp (hR hh)).2 ha
  refine split_general h (W' := W6 W Adj u v p R) (fun k a b => ?_) (fun k hk1 hkp a b ha => ?_) (by omega) R hR (fun a b hab => ?_) (fun a b hab => ?_) (fun k hk a b hab => ?_) hu hv
  · simp only [W6, h.symm k a b, and_comm (a := a ∈ ball Adj u v p), and_comm (a := a ∈ ball Adj u v (p - 1) \ R), and_comm (a := a ∈ R)]
    split
    · rfl
    · split
      · congr 1; rw [eq_iff_iff]; tauto
      · rfl
  · by_cases hz : W k a b = 0
    · simp only [W6, hz]; simp
    have hb := ball_nb h ha hz
    have hbp : ∀ r, p - k + 1 ≤ r → b ∈ ball Adj u v r := fun r hr => ball_mono hr hb
    have hap : ∀ r, p - k ≤ r → a ∈ ball Adj u v r := fun r hr => ball_mono hr ha
    simp only [W6]
    by_cases h1 : k = 1
    · rw [ite_eq_left h1, ite_eq_left ⟨hap _ (by omega), hbp _ (by omega)⟩]
    · rw [ite_eq_right h1]
      by_cases h2 : k = 2
      · rw [ite_eq_left h2, ite_eq_left ⟨hap _ (by omega), hbp _ (by omega), fun hh => hnR a (hap _ (by omega)) hh.1⟩]
      · rw [ite_eq_right h2, ite_eq_left ⟨mem_sdiff.mpr ⟨hap _ (by omega), hnR a (hap _ (by omega))⟩, mem_sdiff.mpr ⟨hbp _ (by omega), hnR b (hbp _ (by omega))⟩⟩]
  · simp only [W6, ite_true] at hab; by_contra hn; simp [hn] at hab
  · simp only [W6] at hab; by_contra hn; simp [hn] at hab
  · simp only [W6, show ¬ k = 1 by omega, show ¬ k = 2 by omega, ite_false] at hab; by_contra hn
    rw [ite_eq_right (fun hh => hn hh.1)] at hab; exact hab rfl

/-- the links used in Corollary 4: links of `G[L_{p-1}]` and between `L_{p-1}` and the shell in layer 1, links of `G[L_{p-1}]` later -/
def W4 (W : ℕ → V → V → ℝ) (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p k : ℕ) (a b : V) : ℝ :=
  if k = 1 then (if a ∈ ball Adj u v p ∧ b ∈ ball Adj u v p ∧ (a ∈ ball Adj u v (p - 1) ∨ b ∈ ball Adj u v (p - 1)) then W k a b else 0)
  else (if a ∈ ball Adj u v (p - 1) ∧ b ∈ ball Adj u v (p - 1) then W k a b else 0)
/-- `f(s)`: cut probability of the circuit on the qubits `L_{p-1}` with the shell bits `s` -/
def shellProb (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p : ℕ) (hu : u ∈ ball Adj u v (p - 1) \ ∅) (hv : v ∈ ball Adj u v (p - 1) \ ∅)
    (s : ↥(ball Adj u v p \ ball Adj u v (p - 1)) → Bool) : ℂ :=
  ∑ a : ↥(ball Adj u v (p - 1) \ ∅) → Bool, if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then
    ((‖stateV (fun k a => phase (W4 W Adj u v p k) (cfg (ball Adj u v (p - 1) \ ∅) ∅ (ball Adj u v p \ ball Adj u v (p - 1)) a (fun _ => false) s)) β p a‖ ^ 2 : ℝ) : ℂ) else 0

/-- **Corollary 4 (classical shell).** -/
theorem classical_shell (h : Model W Adj) (hp : 1 ≤ p) (hu : u ∈ ball Adj u v (p - 1) \ ∅) (hv : v ∈ ball Adj u v (p - 1) \ ∅) :
    cutProb W β (fun _ => ∅) (fun _ => ∅) p u v = 1 / 2 ^ #(ball Adj u v p \ ball Adj u v (p - 1)) * ∑ s, shellProb W β Adj u v p hu hv s := by
  have hm : ball Adj u v (p - 1) ⊆ ball Adj u v p := ball_mono (by omega)
  have := split_general (β := β) h (W' := W4 W Adj u v p) (fun k a b => by
      simp only [W4, h.symm k a b]
      split <;> · congr 1; rw [eq_iff_iff]; tauto) (fun k hk1 hkp a b ha => ?_) hp ∅ (empty_subset _) (fun a b hab => ?_) (fun a b hab => ?_) (fun k hk a b hab => ?_) hu hv
  · rw [this]; congr 1; refine Finset.sum_congr rfl fun s _ => ?_
    have hun : ∀ f : (↥(∅ : Finset V) → Bool) → ℂ, ∑ x, f x = f (fun _ => false) := fun f => by
      rw [Fintype.sum_eq_single (fun _ => false)]
      intro x hx; exact absurd (funext fun a => (Finset.notMem_empty _ a.2).elim) hx
    rw [hun, hun, hun, Finset.prod_of_isEmpty, one_mul, shellProb]
    refine Finset.sum_congr rfl fun a _ => ?_
    split
    · simp only [Phi, ite_self, RCLike.star_def]; rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    · rfl
  · by_cases hz : W k a b = 0
    · simp only [W4, hz]; simp
    have hb := ball_nb h ha hz
    have hbp : ∀ r, p - k + 1 ≤ r → b ∈ ball Adj u v r := fun r hr => ball_mono hr hb
    have hap : ∀ r, p - k ≤ r → a ∈ ball Adj u v r := fun r hr => ball_mono hr ha
    simp only [W4]
    by_cases h1 : k = 1
    · rw [ite_eq_left h1, ite_eq_left ⟨hap _ (by omega), hbp _ (by omega), Or.inl (hap _ (by omega))⟩]
    · rw [ite_eq_right h1, ite_eq_left ⟨hap _ (by omega), hbp _ (by omega)⟩]
  · simp only [W4, ite_true] at hab; by_contra hn; simp [hn] at hab
  · simp only [W4] at hab; by_contra hn; simp [hn] at hab
  · simp only [W4, show ¬ k = 1 by omega, ite_false] at hab; by_contra hn
    rw [ite_eq_right (fun hh => hn (by simpa using hh.1))] at hab; exact hab rfl

/-! ### Proposition 5: the sequential schedule as a list of gates -/
/-- gates: phase `exp(i g [x_a ≠ x_b])`, mixer `exp(-i b X_a)`, measurement of `a` in the `Z` basis -/
inductive Gate (V : Type*) where
  | ph (a b : V) (g : ℝ)
  | mix (a : V) (b : ℝ)
  | meas (a : V)
/-- phase function of one link -/
def link (a b : V) (g : ℝ) (x : V → Bool) : ℝ := if x a ≠ x b then g else 0
/-- action of a gate on the density matrix -/
def Gate.act : Gate V → Op V → Op V
  | .ph a b g, r => cost (link a b g) * r * star (cost (link a b g))
  | .mix a b, r => mixer1 a b * r * star (mixer1 a b)
  | .meas a, r => deph {a} r
/-- run a list of gates, first gate first -/
def run : List (Gate V) → Op V → Op V
  | [], r => r
  | g :: L, r => run L (g.act r)
/-- the same gate acting on an observable -/
def Gate.dual : Gate V → Op V → Op V
  | .ph a b g, A => cD (link a b g) A
  | .mix a b, A => cm1 a b A
  | .meas a, A => deph {a} A
def heis : List (Gate V) → Op V → Op V
  | [], A => A
  | g :: L, A => g.dual (heis L A)
lemma heis_append (L M : List (Gate V)) (A : Op V) : heis (L ++ M) A = heis L (heis M A) := by
  induction L with
  | nil => rfl
  | cons g L ih => simp only [List.cons_append, heis, ih]
lemma mixer1_star (w : V) (b : ℝ) : star (mixer1 w b) = (Real.cos b : ℂ) • (1 : Op V) + (Complex.I * Real.sin b) • Xo w := by
  simp [mixer1, star_sub, star_smul, Xo_star, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
lemma cm1_eq (w : V) (b : ℝ) (B : Op V) : cm1 w b B = star (mixer1 w b) * B * mixer1 w b := by
  rw [mixer1_star, mixer1]; ext x y
  simp only [mul_sub, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, mul_Xo, Xo_mul, smul_eq_mul, cm1]
  linear_combination ((Real.sin b : ℂ) ^ 2 * B (flip w x) (flip w y)) * Complex.I_sq
lemma trace_run (L : List (Gate V)) (r A : Op V) : trace (run L r * A) = trace (r * heis L A) := by
  induction L generalizing r with
  | nil => rfl
  | cons g L ih =>
    rw [run, ih, heis]
    cases g with
    | ph a b g => simp only [Gate.act, Gate.dual, cD]; rw [mul_assoc, mul_assoc, trace_mul_comm]; simp only [mul_assoc]
    | mix a b => simp only [Gate.act, Gate.dual, cm1_eq]; rw [mul_assoc, mul_assoc, trace_mul_comm]; simp only [mul_assoc]
    | meas a => simp only [Gate.act, Gate.dual]; rw [trace_deph]

/-- gates for the links of `w` in one cost layer with weights `t`, without the links to `e` -/
def phs (Adj : V → V → Prop) [DecidableRel Adj] (t : V → V → ℝ) (w : V) (e : Finset V) : List (Gate V) :=
  ((univ.filter fun a => Adj w a) \ e).toList.map fun a => .ph w a (t w a)
/-- treat the neighbours `l` one after the other: all first-layer links of `w` that have not been applied yet, mixer 1 on `w`, measurement of `w` -/
def steps (Adj : V → V → Prop) [DecidableRel Adj] (t : V → V → ℝ) (b : ℝ) : Finset V → List V → List (Gate V)
  | _, [] => []
  | e, w :: r => phs Adj t w e ++ (.mix w b :: .meas w :: steps Adj t b (insert w e) r)
/-- last part: first-layer link of the edge, mixer 1 on `u, v`, second cost layer, mixer 2, measurement -/
def finish (Adj : V → V → Prop) [DecidableRel Adj] (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (u v : V) (e : Finset V) : List (Gate V) :=
  phs Adj (W 1) u e ++ (.mix u (β 1) :: .mix v (β 1) :: (phs Adj (W 2) u ∅ ++ (phs Adj (W 2) v {u} ++ [.mix u (β 2), .mix v (β 2), .meas u, .meas v])))
/-- the sequential schedule for the order `l` of the neighbours of the edge; `v` is the late end -/
def schedule (Adj : V → V → Prop) [DecidableRel Adj] (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (u v : V) (l : List V) : List (Gate V) :=
  steps Adj (W 1) (β 1) ∅ l ++ finish Adj W β u v l.toFinset

/-! #### The schedule gives the right probability -/
lemma cD_cD (φ ψ : (V → Bool) → ℝ) (A : Op V) : cD φ (cD ψ A) = cD (fun x => φ x + ψ x) A := by
  ext x y; rw [cD_apply, cD_apply, cD_apply, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
lemma heis_links (t : V → ℝ) (w : V) (N : List V) (A : Op V) (hN : N.Nodup) :
    heis (N.map fun a => Gate.ph w a (t a)) A = cD (csum t w N.toFinset) A := by
  induction N with
  | nil => simp only [List.map_nil, heis, List.toFinset_nil]; rw [cD_of_zero A]; intro x y _; simp [csum]
  | cons a N ih =>
    rw [List.nodup_cons] at hN
    rw [List.map_cons, heis, ih hN.2, Gate.dual, cD_cD]; congr 1; funext x
    rw [csum, csum, List.toFinset_cons, Finset.sum_insert (by simpa using hN.1), link, ne_sg]; ring_nf
/-- weights without the links to `e` -/
def cut0 (t : V → V → ℝ) (e : Finset V) (a b : V) : ℝ := if a ∈ e ∨ b ∈ e then 0 else t a b
lemma heis_phs {t : V → V → ℝ} (hA : ∀ a b, t a b ≠ 0 → Adj a b) (w : V) (e : Finset V) (hw : w ∉ e) (A : Op V) :
    heis (phs Adj t w e) A = cD (csum (cut0 t e w) w univ) A := by
  rw [phs, heis_links (t w) w _ A (Finset.nodup_toList _)]; congr 1; funext x
  rw [Finset.toList_toFinset, csum, csum]
  refine (Finset.sum_congr rfl fun a ha => ?_).trans (Finset.sum_subset (subset_univ _) fun a _ ha => ?_)
  · have : a ∉ e := (mem_sdiff.mp ha).2
    simp [cut0, hw, this]
  · by_cases h1 : a ∈ e
    · simp [cut0, h1]
    · have : t w a = 0 := by by_contra h2; exact ha (by simp [h1, hA w a h2])
      simp [cut0, this]
lemma phase_cut {t : V → V → ℝ} (hs : ∀ a b, t a b = t b a) (h0 : ∀ a, t a a = 0) (e : Finset V) (w : V) (x : V → Bool) :
    phase (cut0 t e) x = csum (cut0 t e w) w univ x + phase (cut0 t (insert w e)) x := by
  have hM : Model (fun _ => t) (fun _ _ => True) := ⟨fun _ => hs, fun _ => h0, fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩
  have := phase_del hM (fun _ => e) (fun _ => insert w e) 0 w rfl x
  rw [add_comm]; exact this

/-- mixers on the nodes of a list, acting on an observable -/
def cms (b : ℝ) : List V → Op V → Op V
  | [], A => A
  | w :: r, A => cm1 w b (cms b r A)
/-- `A` commutes with `Z_w` -/
def ZT (w : V) (A : Op V) : Prop := ∀ x y, x w ≠ y w → A x y = 0
lemma ZT_cm1 {a w : V} (h : a ≠ w) {A : Op V} (hA : ZT a A) (b : ℝ) : ZT a (cm1 w b A) := fun x y hxy => by
  simp only [cm1]
  rw [hA x y hxy, hA (flip w x) (flip w y) (by rwa [flip_ne h, flip_ne h]), hA (flip w x) y (by rwa [flip_ne h]), hA x (flip w y) (by rwa [flip_ne h])]; simp
lemma ZT_cms {a : V} {A : Op V} (hA : ZT a A) (b : ℝ) (l : List V) (h : a ∉ l) : ZT a (cms b l A) := by
  induction l with
  | nil => exact hA
  | cons w r ih =>
    simp only [List.mem_cons, not_or] at h
    exact ZT_cm1 h.1 (ih h.2) b
lemma ZT_cD {a : V} {A : Op V} (hA : ZT a A) (φ : (V → Bool) → ℝ) : ZT a (cD φ A) := fun x y hxy => by rw [cD_apply, hA x y hxy, mul_zero]
lemma deph_ZT {a : V} {A : Op V} (hA : ZT a A) : deph {a} A = A := by
  ext x y; by_cases h : x a = y a
  · simp [deph, h]
  · simp [deph, h, hA x y h]
lemma cm1_cD {w : V} {φ : (V → Bool) → ℝ} (h : ∀ x, φ (flip w x) = φ x) (b : ℝ) (A : Op V) : cm1 w b (cD φ A) = cD φ (cm1 w b A) := by
  ext x y; simp only [cm1, cD_apply, h]; ring
lemma cms_cD {φ : (V → Bool) → ℝ} (b : ℝ) (l : List V) (h : ∀ w ∈ l, ∀ x, φ (flip w x) = φ x) (A : Op V) : cms b l (cD φ A) = cD φ (cms b l A) := by
  induction l with
  | nil => rfl
  | cons w r ih => rw [cms, cms, ih fun a ha => h a (List.mem_cons_of_mem _ ha), cm1_cD (h w (List.mem_cons_self))]

/-- phases applied in `steps` -/
def sph (t : V → V → ℝ) : Finset V → List V → (V → Bool) → ℝ
  | _, [], _ => 0
  | e, w :: r, x => csum (cut0 t e w) w univ x + sph t (insert w e) r x
lemma csum_flip {t : V → V → ℝ} {e : Finset V} {a w : V} (ha : a ∈ e) (hw : w ≠ a) (x) : csum (cut0 t e w) w univ (flip a x) = csum (cut0 t e w) w univ x := by
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b = a
  · subst hb; simp [cut0, ha]
  · rw [flip_ne hb, flip_ne hw]
lemma sph_flip {t : V → V → ℝ} (l : List V) (e : Finset V) {a : V} (ha : a ∈ e) (hl : a ∉ l) (x) : sph t e l (flip a x) = sph t e l x := by
  induction l generalizing e with
  | nil => rfl
  | cons w r ih =>
    simp only [List.mem_cons, not_or] at hl
    rw [sph, sph, csum_flip ha (Ne.symm hl.1), ih _ (mem_insert_of_mem ha) hl.2]
lemma heis_steps {t : V → V → ℝ} (hA : ∀ a b, t a b ≠ 0 → Adj a b) (b : ℝ) (l : List V) (e : Finset V) (hl : l.Nodup) (he : ∀ w ∈ l, w ∉ e) (A : Op V) (hZ : ∀ w ∈ l, ZT w A) :
    heis (steps Adj t b e l) A = cD (sph t e l) (cms b l A) := by
  induction l generalizing e with
  | nil => rw [steps, heis, cms, cD_of_zero A]; intro x y _; rfl
  | cons w r ih =>
    rw [List.nodup_cons] at hl
    have hwe := he w List.mem_cons_self
    rw [steps, heis_append, heis, heis, ih (insert w e) hl.2 (fun a ha => by
      rw [mem_insert, not_or]; exact ⟨fun h => hl.1 (h ▸ ha), he a (List.mem_cons_of_mem _ ha)⟩) (fun a ha => hZ a (List.mem_cons_of_mem _ ha)), Gate.dual, Gate.dual]
    rw [deph_ZT (ZT_cD (ZT_cms (hZ w List.mem_cons_self) b r hl.1) _), cm1_cD (fun x => sph_flip r _ (mem_insert_self _ _) hl.1 x), heis_phs hA w e hwe, cD_cD]; rfl
lemma phase_sph {t : V → V → ℝ} (hs : ∀ a b, t a b = t b a) (h0 : ∀ a, t a a = 0) (l : List V) (e : Finset V) (x : V → Bool) :
    phase (cut0 t e) x = sph t e l x + phase (cut0 t (e ∪ l.toFinset)) x := by
  induction l generalizing e with
  | nil => simp [sph]
  | cons w r ih =>
    rw [phase_cut hs h0 e w, ih (insert w e), sph, List.toFinset_cons, insert_union, ← union_insert]; ring

/-- mixers on nodes where `A` acts as the identity can be left out -/
lemma triv_cm1 {a w : V} (haw : a ≠ w) {B : Op V} (h1 : Triv a B) (b : ℝ) : Triv a (cm1 w b B) := by
  have hf : ∀ x : V → Bool, flip w (flip a x) = flip a (flip w x) := fun x => by
    ext c; by_cases h1 : c = a <;> by_cases h2 : c = w <;> simp_all [flip, Function.update]
  have e : ∀ x y, B (flip a x) (flip a y) = B x y := fun x y => congrFun (congrFun h1.2 x) y
  exact ⟨ZT_cm1 haw h1.1 b, by ext x y; simp only [cX, cm1, hf, e]⟩
lemma cm1_triv {a : V} {B : Op V} (h1 : Triv a B) (b : ℝ) : cm1 a b B = B := by
  obtain ⟨_, _, h3⟩ := dbl b
  have e : ∀ x y, B (flip a x) (flip a y) = B x y := fun x y => congrFun (congrFun h1.2 x) y
  ext x y
  have e2 : B (flip a x) y = B x (flip a y) := by rw [← e x (flip a y), flip_flip]
  simp only [cm1, e, e2]; linear_combination (B x y) * h3
/-- mixers on the nodes of `F` -/
def mixS (F : Finset V) (b : ℝ) : Op V := fun x y => if ∀ a, a ∉ F → x a = y a then ∏ a ∈ F, mx b (x a) (y a) else 0
lemma mixS_insert {w : V} {F : Finset V} (hw : w ∉ F) (b : ℝ) : mixS (insert w F) b = mixS F b * mixer1 w b := by
  ext x y
  have h1 : (mixS F b * mixer1 w b) x y = (Real.cos b : ℂ) * mixS F b x y - Complex.I * Real.sin b * mixS F b x (flip w y) := by
    simp only [mixer1, mul_sub, mul_smul_comm, mul_one, Matrix.sub_apply, Matrix.smul_apply, mul_Xo, smul_eq_mul]
  rw [h1]
  have h2 : ∀ a ∈ F, mx b (x a) (flip w y a) = mx b (x a) (y a) := fun a ha => by
    have : a ≠ w := by rintro rfl; exact hw ha
    rw [flip_ne this]
  have h3 : (∀ a, a ∉ F → x a = y a) ↔ ((∀ a, a ∉ insert w F → x a = y a) ∧ x w = y w) := by
    constructor
    · intro h; exact ⟨fun a ha => h a fun h' => ha (mem_insert_of_mem h'), h w hw⟩
    · rintro ⟨h, h'⟩ a ha; by_cases e : a = w
      · rw [e, h']
      · exact h a (by simp [e, ha])
  have h4 : (∀ a, a ∉ F → x a = flip w y a) ↔ ((∀ a, a ∉ insert w F → x a = y a) ∧ x w = !y w) := by
    constructor
    · intro h; refine ⟨fun a ha => ?_, by rw [h w hw, flip_self]⟩
      simp only [mem_insert, not_or] at ha; rw [h a ha.2, flip_ne ha.1]
    · rintro ⟨h, h'⟩ a ha; by_cases e : a = w
      · rw [e, h', flip_self]
      · rw [flip_ne e]; exact h a (by simp [e, ha])
  simp only [mixS, h3, h4, Finset.prod_insert hw, Finset.prod_congr rfl h2]
  by_cases h5 : ∀ a, a ∉ insert w F → x a = y a
  · have h6 := eq_true h5; simp only [h6, true_and, ite_true]; cases x w <;> cases y w <;> simp [mx]
  · have h6 := eq_false h5; simp only [h6, false_and, ite_false]; ring
lemma cms_mixS (b : ℝ) (l : List V) (hl : l.Nodup) (A : Op V) : cms b l A = star (mixS l.toFinset b) * A * mixS l.toFinset b := by
  induction l with
  | nil =>
    have : mixS (∅ : Finset V) b = 1 := by
      ext x y; by_cases h : x = y
      · subst h; simp [mixS, Matrix.one_apply]
      · have : ¬ ∀ a, x a = y a := fun h' => h (funext h')
        simp [mixS, this, Matrix.one_apply, h]
    simp [cms, this]
  | cons w r ih =>
    rw [List.nodup_cons] at hl
    rw [cms, ih hl.2, List.toFinset_cons, mixS_insert (by simpa using hl.1), cm1_eq, star_mul]; simp only [mul_assoc]
lemma triv_cms {a : V} {A : Op V} (h : Triv a A) (b : ℝ) (l : List V) (ha : a ∉ l) : Triv a (cms b l A) := by
  induction l with
  | nil => exact h
  | cons w r ih => simp only [List.mem_cons, not_or] at ha; exact triv_cm1 ha.1 (ih ha.2) b
lemma cms_skip (b : ℝ) (m l : List V) (hm : m.Nodup) (hd : ∀ a ∈ m, a ∉ l) (A : Op V) (h : ∀ a ∈ m, Triv a A) : cms b (m ++ l) A = cms b l A := by
  induction m with
  | nil => rfl
  | cons w r ih =>
    rw [List.nodup_cons] at hm
    rw [List.cons_append, cms, ih hm.2 (fun a ha => hd a (List.mem_cons_of_mem _ ha)) (fun a ha => h a (List.mem_cons_of_mem _ ha)),
      cm1_triv (triv_cms (h w List.mem_cons_self) b l (hd w List.mem_cons_self))]
/-- the full mixer layer can be replaced by the mixers on `l` if the observable is trivial elsewhere -/
lemma cM_cms (b : ℝ) (l : List V) (hl : l.Nodup) (A : Op V) (h : ∀ a, a ∉ l → Triv a A) : cM b A = cms b l A := by
  set m := (univ \ l.toFinset).toList with hm
  have hmem : ∀ a, a ∈ m ↔ a ∉ l := fun a => by simp [hm]
  rw [← cms_skip b m l (Finset.nodup_toList _) (fun a ha => (hmem a).mp ha) A (fun a ha => h a ((hmem a).mp ha)), cms_mixS]
  · have : mixS (m ++ l).toFinset b = (mixer b : Op V) := by
      have hu : (m ++ l).toFinset = univ := by ext a; simp only [List.toFinset_append, mem_union, List.mem_toFinset, hmem, mem_univ, iff_true]; tauto
      rw [hu]; ext x y; simp [mixS, mixer]
    rw [this]; rfl
  · rw [List.nodup_append]; exact ⟨Finset.nodup_toList _, hl, fun a ha c hc hac => (hmem a).mp ha (hac ▸ hc)⟩
lemma cms_append (b : ℝ) (l m : List V) (A : Op V) : cms b (l ++ m) A = cms b l (cms b m A) := by
  induction l with
  | nil => rfl
  | cons w r ih => rw [List.cons_append, cms, cms, ih]
/-- phases of links between nodes where `A` is trivial can be left out -/
lemma cD_skip {t : V → V → ℝ} {φ : (V → Bool) → ℝ} {A : Op V} (h : ∀ a b, t a b ≠ 0 → ZT a A ∧ ZT b A) : cD (fun x => φ x + phase t x) A = cD φ A := by
  rw [← cD_cD]; congr 1
  refine cD_of_zero _ _ fun x y hxy => phase_congr fun a b hab => ?_
  constructor
  · by_contra hne; exact hxy ((h a b hab).1 x y hne)
  · by_contra hne; exact hxy ((h a b hab).2 x y hne)

/-- **Proposition 5, first part.** The shell and all nodes outside the inner ball are random bits from the start (`deph (univ \ L_1)`). Running the sequential
schedule for any order `l` of the neighbours of the edge gives the cut probability of the full circuit. -/
theorem schedule_correct (h : Model W Adj) (huv : Adj u v) (l : List V) (hl : l.Nodup) (hN : ∀ a, a ∈ l ↔ a ∈ ball Adj u v 1 ∧ a ≠ u ∧ a ≠ v) (hne : u ≠ v) :
    trace (run (schedule Adj W β u v l) (deph (univ \ ball Adj u v 1) plusState) * cutP u v) = cutProb W β (fun _ => ∅) (fun _ => ∅) 2 u v := by
  have hb0 : ∀ a, a ∉ ball Adj u v 0 ↔ a ≠ u ∧ a ≠ v := fun a => by simp [ball]
  have hb1 : ∀ a, a ∈ ball Adj u v 1 ↔ a = u ∨ a = v ∨ a ∈ l := fun a => by
    rw [hN]; have : a = u ∨ a = v → a ∈ ball Adj u v 1 := fun h' => ball_mono (Nat.zero_le 1) (by simp [ball, h'])
    tauto
  have hcP : ∀ a, a ∉ ball Adj u v 0 → Triv a (cutP u v) := fun a ha => by
    have h1 := triv_cP (Adj := Adj) ha
    have e : cutP u v = cP u v + (1/2 : ℂ) • 1 := by simp [cP]
    refine ⟨fun x y hxy => diagonal_apply_ne _ fun h' => hxy (by rw [h']), ?_⟩
    rw [e]; ext x y
    have h2 := congrFun (congrFun h1.2 x) y
    simp only [cX, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, flip_inj] at h2 ⊢; rw [h2]
  have hZP : ∀ a, ZT a (cutP u v) := fun a x y hxy => diagonal_apply_ne _ fun h' => hxy (by rw [h'])
  have nb : ∀ {k a b r}, a ∈ ball Adj u v r → W k a b ≠ 0 → b ∈ ball Adj u v (r+1) := fun ha hW => ball_nb h ha hW
  have hnd : [u, v].Nodup := by simp [hne]
  -- the observable after mixer 1
  set A1 := cD (phase (W 2)) (cM (β 2) (cutP u v)) with hA1
  have hB2 : cM (β 2) (cutP u v) = cms (β 2) [u, v] (cutP u v) := cM_cms _ _ hnd _ fun a ha => hcP a ((hb0 a).mpr (by simpa using ha))
  have hB2t : ∀ a, a ∉ ball Adj u v 0 → Triv a (cM (β 2) (cutP u v)) := fun a ha => triv_cM (hcP a ha) _
  have hA1t : ∀ a, a ∉ ball Adj u v 1 → Triv a A1 := fun a ha => by
    refine triv_cD _ (h.symm 2) (h.loop 2) (hB2t a fun h' => ha (ball_mono (Nat.zero_le 1) h')) fun b hb => (hB2t b fun h' => ha ?_).1
    exact nb h' (by rwa [h.symm] at hb)
  have hA1z : ∀ a, a ∉ ball Adj u v 0 → ZT a A1 := fun a ha => ZT_cD (hB2t a ha).1 _
  -- second part of the schedule
  have c0 : ∀ k, cut0 (W k) ∅ = W k := fun k => by funext a b; simp [cut0]
  have hfin2 : heis (phs Adj (W 2) u ∅ ++ (phs Adj (W 2) v {u} ++ [.mix u (β 2), .mix v (β 2), .meas u, .meas v])) (cutP u v) = A1 := by
    rw [heis_append, heis_append, heis_phs (h.adj 2) u ∅ (by simp), heis_phs (h.adj 2) v {u} (by simpa using hne.symm), cD_cD, hA1, hB2]
    simp only [heis, Gate.dual]
    rw [deph_ZT (hZP v), deph_ZT (hZP u)]
    change cD _ (cms (β 2) [u, v] (cutP u v)) = _
    have e : phase (W 2) = fun x => (csum (cut0 (W 2) ∅ u) u univ x + csum (cut0 (W 2) {u} v) v univ x) + phase (cut0 (W 2) {v, u}) x := by
      funext x
      rw [← c0 2, phase_cut (h.symm 2) (h.loop 2) ∅ u, c0 2, show insert u (∅ : Finset V) = {u} from rfl, phase_cut (h.symm 2) (h.loop 2) {u} v]
      rw [c0 2]; ring
    rw [e, cD_skip]
    intro a b hab
    have h1 : a ∉ ({v, u} : Finset V) ∧ b ∉ ({v, u} : Finset V) := by
      constructor <;> intro h' <;> exact hab (by simp only [cut0]; rw [ite_eq_left]; tauto)
    simp only [mem_insert, mem_singleton, not_or] at h1
    rw [← hB2]
    exact ⟨(hB2t a ((hb0 a).mpr ⟨h1.1.2, h1.1.1⟩)).1, (hB2t b ((hb0 b).mpr ⟨h1.2.2, h1.2.1⟩)).1⟩
  have hul : u ∉ l := fun h' => ((hN u).mp h').2.1 rfl
  have hvl : v ∉ l := fun h' => ((hN v).mp h').2.2 rfl
  have hlb : ∀ w ∈ l, w ∉ ball Adj u v 0 := fun w hw => (hb0 w).mpr ((hN w).mp hw).2
  have key : heis (schedule Adj W β u v l) (cutP u v) = cD (phase (W 1)) (cM (β 1) A1) := by
    have hl1 : (l ++ [u, v]).Nodup := by
      rw [List.nodup_append]; refine ⟨hl, hnd, fun a ha c hc hac => ?_⟩
      subst hac; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl; exacts [hul ha, hvl ha]
    have hcov : ∀ a, a ∉ l ++ [u, v] → a ∉ ball Adj u v 1 := fun a ha h' => by
      rw [hb1] at h'; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha; tauto
    have hB1t : ∀ a, a ∉ ball Adj u v 1 → Triv a (cM (β 1) A1) := fun a ha => triv_cM (hA1t a ha) _
    have hcu : ∀ w ∈ l, ∀ x, csum (cut0 (W 1) l.toFinset u) u univ (flip w x) = csum (cut0 (W 1) l.toFinset u) u univ x := fun w hw x =>
      csum_flip (by simpa using hw) (by rintro rfl; exact hul hw) x
    rw [schedule, heis_append, finish, heis_append, heis, heis, hfin2, heis_phs (h.adj 1) u _ (by simpa using hul)]
    change heis (steps Adj (W 1) (β 1) ∅ l) (cD _ (cms (β 1) [u, v] A1)) = _
    rw [heis_steps (h.adj 1) (β 1) l ∅ hl (by simp) _ (fun w hw => ZT_cD (ZT_cms (hA1z w (hlb w hw)) _ _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ((hN w).mp hw).2)) _), cms_cD (β 1) l hcu, ← cms_append, cD_cD,
      ← cM_cms (β 1) _ hl1 A1 fun a ha => hA1t a (hcov a ha)]
    have e : phase (W 1) = fun x => (sph (W 1) ∅ l x + csum (cut0 (W 1) l.toFinset u) u univ x) + phase (cut0 (W 1) (insert u l.toFinset)) x := by
      funext x
      have h1 := phase_sph (h.symm 1) (h.loop 1) l ∅ x
      rw [c0 1, empty_union, phase_cut (h.symm 1) (h.loop 1) l.toFinset u] at h1; rw [h1]; ring
    rw [e, cD_skip]
    intro a b hab
    have h1 : a ∉ insert u l.toFinset ∧ b ∉ insert u l.toFinset ∧ W 1 a b ≠ 0 := by
      refine ⟨fun h' => hab ?_, fun h' => hab ?_, fun h' => hab ?_⟩
      · simp only [cut0]; rw [ite_eq_left (Or.inl h')]
      · simp only [cut0]; rw [ite_eq_left (Or.inr h')]
      · simp [cut0, h']
    simp only [mem_insert, List.mem_toFinset, not_or] at h1
    -- a neighbour of `v` is `u` or in `l`
    have hv : ∀ c d, c = v → W 1 c d ≠ 0 → d = u ∨ d = v ∨ d ∈ l := fun c d hc hW => by
      rw [← hb1]; exact nb (r := 0) (by rw [hc]; simp [ball]) hW
    have ha : a ≠ v := fun h' => by
      rcases hv a b h' h1.2.2 with h2 | h2 | h2
      · exact h1.2.1.1 h2
      · exact h1.2.2 (by rw [h', h2]; exact h.loop 1 v)
      · exact h1.2.1.2 h2
    have hb : b ≠ v := fun h' => by
      rcases hv b a h' (by rw [h.symm]; exact h1.2.2) with h2 | h2 | h2
      · exact h1.1.1 h2
      · exact h1.2.2 (by rw [h', h2]; exact h.loop 1 v)
      · exact h1.1.2 h2
    exact ⟨(hB1t a fun h' => by rw [hb1] at h'; tauto).1, (hB1t b fun h' => by rw [hb1] at h'; tauto).1⟩
  rw [trace_run, key, trace_deph]
  have hA0 : deph (univ \ ball Adj u v 1) (cD (phase (W 1)) (cM (β 1) A1)) = cD (phase (W 1)) (cM (β 1) A1) := by
    ext x y; simp only [deph]; split
    · rfl
    · rename_i hn; push Not at hn; obtain ⟨a, ha, hxy⟩ := hn
      exact (ZT_cD (triv_cM (hA1t a (mem_sdiff.mp ha).2) (β 1)).1 _ x y hxy).symm
  rw [hA0, cutProb, ← phi_eq_trace]
  have e0 : ∀ X, trace (plusState * X) = ev (V := V) X := fun X => by
    have := phi_eq_trace (W := W) (β := β) (T := fun _ => ∅) 0 X
    rw [rho, deph_empty] at this; exact this.symm
  rw [e0]
  change _ = ev (step W β (fun _ => ∅) 1 (step W β (fun _ => ∅) 2 (cutP u v)))
  simp only [step, bk, deph_empty]; rfl

/-! #### Number of qubits -/
/-- largest number of open qubits while a list of gates runs. `cl`: nodes that are classical bits, `O`: open qubits. A node gets its qubit at its first
gate and loses it when it is measured; a gate on a classical bit needs no qubit -/
def width : Finset V → Finset V → List (Gate V) → ℕ
  | _, O, [] => #O
  | cl, O, .ph a b _ :: L => max #(O ∪ ({a, b} \ cl)) (width cl (O ∪ ({a, b} \ cl)) L)
  | cl, O, .mix a _ :: L => max #(O ∪ ({a} \ cl)) (width cl (O ∪ ({a} \ cl)) L)
  | cl, O, .meas a :: L => max #(O ∪ ({a} \ cl)) (width (insert a cl) ((O ∪ ({a} \ cl)).erase a) L)
/-- nodes of `N` that have a neighbour in `D` and are not in `D` -/
def border (Adj : V → V → Prop) [DecidableRel Adj] (N D : Finset V) : Finset V := N.filter fun a => a ∉ D ∧ ∃ d ∈ D, Adj d a
/-- `max (2, max_j (2 + b_j + e_j))`: `b_j + e_j` is the number of nodes among the untreated neighbours and `v` with a treated neighbour -/
def peak (Adj : V → V → Prop) [DecidableRel Adj] (N : Finset V) (l : List V) : ℕ := max 2 ((range l.length).sup fun j => 2 + #(border Adj N (l.take (j+1)).toFinset))

lemma width_links (cl : Finset V) {w : V} (hw : w ∉ cl) (t : V → ℝ) (N : List V) (O : Finset V) (b : ℝ) (M : List (Gate V)) :
    width cl O ((N.map fun a => Gate.ph w a (t a)) ++ .mix w b :: M) = max #(O ∪ insert w (N.toFinset \ cl)) (width cl (O ∪ insert w (N.toFinset \ cl)) M) := by
  induction N generalizing O with
  | nil =>
    have : O ∪ ({w} \ cl) = O ∪ insert w (([] : List V).toFinset \ cl) := by
      ext a; simp only [mem_union, mem_sdiff, mem_singleton, List.toFinset_nil, empty_sdiff, insert_empty_eq]
      constructor
      · tauto
      · rintro (h | rfl); exacts [Or.inl h, Or.inr ⟨rfl, hw⟩]
    rw [List.map_nil, List.nil_append, width, this]
  | cons a N ih =>
    rw [List.map_cons, List.cons_append, width, ih]
    have : O ∪ ({w, a} \ cl) ∪ insert w (N.toFinset \ cl) = O ∪ insert w ((a :: N).toFinset \ cl) := by
      ext c; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton, List.toFinset_cons, List.mem_toFinset]
      by_cases h : c = w
      · subst h; tauto
      · tauto
    rw [this, ← max_assoc, max_eq_right (Finset.card_le_card ?_)]
    rw [← this]; exact subset_union_left

lemma width_le (F : Finset V) (L : List (Gate V)) : ∀ (cl O : Finset V), O ⊆ F → (∀ g ∈ L, match g with
    | .ph a b _ => a ∈ F ∪ cl ∧ b ∈ F ∪ cl
    | .mix a _ => a ∈ F ∪ cl
    | .meas a => a ∈ F ∪ cl) → width cl O L ≤ #F := by
  induction L with
  | nil => intro cl O hO _; exact Finset.card_le_card hO
  | cons g L ih =>
    intro cl O hO hg
    have h0 := hg g List.mem_cons_self
    have h1 : ∀ g ∈ L, _ := fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
    cases g with
    | ph a b x =>
      have hs : O ∪ ({a, b} \ cl) ⊆ F := union_subset hO fun c hc => by
        simp only [mem_sdiff, mem_insert, mem_singleton] at hc
        rcases hc with ⟨rfl | rfl, h2⟩
        · exact (mem_union.mp h0.1).resolve_right h2
        · exact (mem_union.mp h0.2).resolve_right h2
      exact max_le (Finset.card_le_card hs) (ih _ _ hs h1)
    | mix a x =>
      have hs : O ∪ ({a} \ cl) ⊆ F := union_subset hO fun c hc => by
        simp only [mem_sdiff, mem_singleton] at hc
        rcases hc with ⟨rfl, h2⟩; exact (mem_union.mp h0).resolve_right h2
      exact max_le (Finset.card_le_card hs) (ih _ _ hs h1)
    | meas a =>
      have hs : O ∪ ({a} \ cl) ⊆ F := union_subset hO fun c hc => by
        simp only [mem_sdiff, mem_singleton] at hc
        rcases hc with ⟨rfl, h2⟩; exact (mem_union.mp h0).resolve_right h2
      refine max_le (Finset.card_le_card hs) (ih _ _ ((erase_subset _ _).trans hs) fun g' hg' => ?_)
      have := h1 g' hg'
      cases g' <;> simp only [mem_union, mem_insert] at this ⊢ <;> tauto

lemma sup_range_succ' (n : ℕ) (f : ℕ → ℕ) : (range (n+1)).sup f = max (f 0) ((range n).sup fun j => f (j+1)) := by
  apply le_antisymm
  · refine Finset.sup_le fun j hj => ?_
    rcases j with _ | j
    · exact le_max_left _ _
    · exact le_max_of_le_right (Finset.le_sup (f := fun j => f (j+1)) (by simpa using hj))
  · exact max_le (Finset.le_sup (f := f) (by simp)) (Finset.sup_le fun j hj => Finset.le_sup (f := f) (by simpa using hj))

lemma prop_aux (P D A E : Prop) : (P ∧ ¬D ∧ E) ∨ (A ∧ ¬D) ∧ ¬(¬P ∨ D) ↔ P ∧ ¬D ∧ (A ∨ E) := by tauto
set_option maxHeartbeats 2000000 in
/-- **Proposition 5, second part: the number of qubits.** With the shell classical and one qubit for `u` at the start, the schedule uses
`max (2, max_j (2 + b_j + e_j))` qubits. -/
theorem schedule_width (h : Model W Adj) (huv : Adj u v) (l : List V) (hl : l.Nodup) (hN : ∀ a, a ∈ l ↔ a ∈ ball Adj u v 1 ∧ a ≠ u ∧ a ≠ v) (hne : u ≠ v) :
    width (univ \ ball Adj u v 1) {u} (schedule Adj W β u v l) = peak Adj (insert v l.toFinset) l := by
  have hb1 : ∀ a, a ∈ ball Adj u v 1 ↔ a = u ∨ a = v ∨ a ∈ l := fun a => by
    rw [hN]; have : a = u ∨ a = v → a ∈ ball Adj u v 1 := fun h' => ball_mono (Nat.zero_le 1) (by simp [ball, h'])
    tauto
  have hul : u ∉ l := fun h' => ((hN u).mp h').2.1 rfl
  have hvl : v ∉ l := fun h' => ((hN v).mp h').2.2 rfl
  have nb1 : ∀ c d, (c = u ∨ c = v) → Adj c d → d ∈ ball Adj u v 1 := fun c d hc hA => by
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, by simpa [ball] using hc, h.adjs _ _ hA⟩)
  set N := insert v l.toFinset with hNdef
  set cl0 := univ \ ball Adj u v 1 with hcl
  have hclm : ∀ a, a ∈ cl0 ↔ ¬ (a = u ∨ a = v ∨ a ∈ l) := fun a => by rw [hcl, mem_sdiff, hb1]; simp
  -- the last part uses two qubits
  have hlast : ∀ O : Finset V, u ∈ O → O ⊆ {u, v} → width (cl0 ∪ l.toFinset) O (finish Adj W β u v l.toFinset) = 2 := by
    intro O huO hO
    have hc2 : #({u, v} : Finset V) = 2 := Finset.card_pair hne
    have hmem : ∀ a, a ∈ ({u, v} : Finset V) ∪ (cl0 ∪ l.toFinset) := fun a => by
      simp only [mem_union, mem_insert, mem_singleton, hclm, List.mem_toFinset]; tauto
    apply le_antisymm
    · rw [← hc2]; refine width_le _ _ _ _ hO fun g _ => ?_
      cases g <;> simp only [hmem, and_self]
    · have hucl : u ∉ cl0 ∪ l.toFinset := by simp [hclm, hul]
      rw [finish, phs, width_links _ hucl, Finset.toList_toFinset, ← hc2]
      refine le_max_of_le_left (Finset.card_le_card fun a ha => ?_)
      simp only [mem_insert, mem_singleton] at ha
      simp only [mem_union, mem_insert, mem_sdiff, mem_filter, mem_univ, true_and, List.mem_toFinset, hclm]
      rcases ha with rfl | rfl
      · tauto
      · exact Or.inr (Or.inr ⟨⟨huv, hvl⟩, by tauto⟩)
  -- one neighbour after the other; `D` = treated nodes
  have key : ∀ (r : List V) (D : Finset V), r.Nodup → (∀ a ∈ r, a ∉ D) → D ∪ r.toFinset = l.toFinset →
      width (cl0 ∪ D) (insert u (border Adj N D)) (steps Adj (W 1) (β 1) D r ++ finish Adj W β u v l.toFinset)
        = max 2 ((range r.length).sup fun j => 2 + #(border Adj N (D ∪ (r.take (j+1)).toFinset))) := by
    intro r; induction r with
    | nil =>
      intro D _ _ hD
      simp only [List.toFinset_nil, union_empty] at hD
      subst hD
      rw [steps, List.nil_append, hlast _ (mem_insert_self _ _)]
      · simp
      · intro a ha
        simp only [border, hNdef, mem_insert, mem_filter, List.mem_toFinset, mem_singleton] at ha ⊢; tauto
    | cons w r ih =>
      intro D hr hD hDr
      rw [List.nodup_cons] at hr
      have hwD := hD w List.mem_cons_self
      have hwl : w ∈ l := by rw [← List.mem_toFinset, ← hDr]; simp
      have hwu : w ≠ u := by rintro rfl; exact hul hwl
      have hwcl : w ∉ cl0 ∪ D := by simp [hclm, hwl, hwD]
      have hset : insert u (border Adj N D) ∪ insert w (((univ.filter fun a => Adj w a) \ D).toList.toFinset \ (cl0 ∪ D)) = insert w (insert u (border Adj N (insert w D))) := by
        ext a
        simp only [Finset.toList_toFinset, border, hNdef, mem_union, mem_insert, mem_filter, mem_sdiff, mem_univ, true_and, List.mem_toFinset, hclm]
        by_cases haw : a = w
        · subst haw; tauto
        · by_cases hau : a = u
          · subst hau; tauto
          · have : (∃ d, (d = w ∨ d ∈ D) ∧ Adj d a) ↔ (Adj w a ∨ ∃ d ∈ D, Adj d a) := by
              constructor
              · rintro ⟨d, rfl | hd, hA⟩; exacts [Or.inl hA, Or.inr ⟨d, hd, hA⟩]
              · rintro (hA | ⟨d, hd, hA⟩); exacts [⟨w, Or.inl rfl, hA⟩, ⟨d, Or.inr hd, hA⟩]
            rw [this]; simp only [haw, hau, false_or]; exact prop_aux _ _ _ _
      have hwb : w ∉ insert u (border Adj N (insert w D)) := by simp [border, hwu]
      have hub : u ∉ border Adj N (insert w D) := by simp [border, hNdef, hne, hul]
      have hcard : #(insert w (insert u (border Adj N (insert w D)))) = 2 + #(border Adj N (insert w D)) := by
        rw [Finset.card_insert_of_notMem hwb, Finset.card_insert_of_notMem hub]; ring
      have hins : insert w (cl0 ∪ D) = cl0 ∪ insert w D := by rw [union_insert]
      have hcl2 : insert w (insert u (border Adj N (insert w D))) ∪ ({w} \ (cl0 ∪ D)) = insert w (insert u (border Adj N (insert w D))) := by
        apply union_eq_left.mpr; intro a ha; simp only [mem_sdiff, mem_singleton] at ha; rw [ha.1]; exact mem_insert_self _ _
      rw [steps, List.append_assoc, phs, List.cons_append, List.cons_append, width_links _ hwcl, hset, width, hcl2, erase_insert hwb, hins,
        ih (insert w D) hr.2 (fun a ha => by
          rw [mem_insert, not_or]; exact ⟨by rintro rfl; exact hr.1 ha, hD a (List.mem_cons_of_mem _ ha)⟩) (by rw [← hDr, List.toFinset_cons]; ext a; simp <;> tauto),
        List.length_cons, sup_range_succ', hcard]
      have e : ∀ j, D ∪ ((w :: r).take (j+1)).toFinset = insert w D ∪ (r.take j).toFinset := fun j => by
        rw [List.take_succ_cons, List.toFinset_cons]; ext a; simp <;> tauto
      simp only [e]
      simp only [List.take_zero, List.toFinset_nil, union_empty]
      omega
  have h0 := key l ∅ hl (by simp) (by simp)
  have hbe : border Adj N ∅ = ∅ := by simp [border]
  simp only [hbe, union_empty, empty_union] at h0
  rw [schedule, peak]; exact h0

/-! #### Pathwidth -/
/-- `G[N]` has a path decomposition with bags of at most `k + 1` nodes -/
def HasPathDecomp (Adj : V → V → Prop) (N : Finset V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (B : ℕ → Finset V), (∀ a ∈ N, ∃ i < n, a ∈ B i) ∧ (∀ a ∈ N, ∀ b ∈ N, Adj a b → ∃ i < n, a ∈ B i ∧ b ∈ B i) ∧
    (∀ i j k, i ≤ j → j ≤ k → k < n → ∀ a, a ∈ B i → a ∈ B k → a ∈ B j) ∧ ∀ i < n, #(B i) ≤ k + 1
/-- pathwidth of `G[N]` -/
def pw (Adj : V → V → Prop) (N : Finset V) : ℕ := sInf {k | HasPathDecomp Adj N k}
lemma pw_exists (Adj : V → V → Prop) (N : Finset V) : HasPathDecomp Adj N (pw Adj N) := by
  have : {k | HasPathDecomp Adj N k}.Nonempty := ⟨#N, 1, fun _ => N, fun a ha => ⟨0, one_pos, ha⟩, fun a ha b hb _ => ⟨0, one_pos, ha, hb⟩, fun _ _ _ _ _ _ _ h _ => h, fun _ _ => Nat.le_succ _⟩
  exact Nat.sInf_mem this

/-- vertex separation is at most the width of a path decomposition: order the nodes by the last bag that contains them -/
lemma order_of_decomp (N : Finset V) (k : ℕ) (hd : HasPathDecomp Adj N k) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = N ∧ ∀ j < l.length, #(border Adj N (l.take (j+1)).toFinset) ≤ k := by
  obtain ⟨n, B, h1, h2, h3, h4⟩ := hd
  let r : V → ℕ := fun a => ((range n).filter fun i => a ∈ B i).sup id
  have hr : ∀ a ∈ N, r a < n ∧ a ∈ B (r a) := fun a ha => by
    obtain ⟨i, hi, hai⟩ := h1 a ha
    obtain ⟨j, hj, hje⟩ := Finset.exists_mem_eq_sup ((range n).filter fun i => a ∈ B i) ⟨i, by simp [hi, hai]⟩ id
    have : r a = j := hje
    simp only [mem_filter, mem_range] at hj; rw [this]; exact hj
  have hrm : ∀ a i, i < n → a ∈ B i → i ≤ r a := fun a i hi hai => Finset.le_sup (f := id) (by simp [hi, hai])
  refine ⟨N.toList.insertionSort fun a b => r a ≤ r b, ?_, ?_, ?_⟩
  · exact (List.perm_insertionSort _ _).nodup_iff.mpr (Finset.nodup_toList _)
  · ext a; simp [(List.perm_insertionSort _ _).mem_iff]
  set l := N.toList.insertionSort fun a b => r a ≤ r b with hl
  have hmem : ∀ a, a ∈ l ↔ a ∈ N := fun a => by rw [hl, (List.perm_insertionSort _ _).mem_iff, Finset.mem_toList]
  have hnd : l.Nodup := (List.perm_insertionSort _ _).nodup_iff.mpr (Finset.nodup_toList _)
  have : Std.Total (fun a b : V => r a ≤ r b) := ⟨fun a b => le_total _ _⟩
  have : IsTrans V (fun a b : V => r a ≤ r b) := ⟨fun a b c => le_trans⟩
  have hs : l.Pairwise fun a b => r a ≤ r b := List.pairwise_insertionSort _ _
  intro j hj
  have hwN : l[j] ∈ N := (hmem _).mp (List.getElem_mem hj)
  -- everything in the border lies in the last bag of `l[j]`, together with `l[j]`
  have hsub : insert l[j] (border Adj N (l.take (j+1)).toFinset) ⊆ B (r l[j]) := by
    intro a ha
    rw [mem_insert] at ha
    rcases ha with rfl | ha
    · exact (hr _ hwN).2
    simp only [border, mem_filter, List.mem_toFinset] at ha
    obtain ⟨haN, hat, d, hdt, hda⟩ := ha
    have hdN : d ∈ N := (hmem d).mp (List.mem_of_mem_take hdt)
    obtain ⟨i, hi, hdi, hai⟩ := h2 d hdN a haN hda
    -- `d` comes before or at `j`, `a` after `j`
    obtain ⟨m, hm, hmd⟩ := List.mem_iff_getElem.mp hdt
    rw [List.length_take] at hm
    rw [List.getElem_take] at hmd
    have hdj : r d ≤ r l[j] := by
      rcases Nat.lt_or_ge m j with h5 | h5
      · rw [← hmd]; exact List.pairwise_iff_getElem.mp hs m j (by omega) hj h5
      · have : m = j := by omega
        subst this; rw [← hmd]
    obtain ⟨q, hq, hqa⟩ := List.mem_iff_getElem.mp ((hmem a).mpr haN)
    have hjq : j < q := by
      by_contra h5
      refine hat (List.mem_iff_getElem.mpr ⟨q, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact hqa⟩)
    have haj : r l[j] ≤ r a := by rw [← hqa]; exact List.pairwise_iff_getElem.mp hs j q hj hq hjq
    exact h3 i (r l[j]) (r a) ((hrm d i hi hdi).trans hdj) haj (hr a haN).1 a hai (hr a haN).2
  have h5 := Finset.card_le_card hsub
  have h6 := h4 _ (hr _ hwN).1
  rw [Finset.card_insert_of_notMem] at h5
  · omega
  · simp only [border, mem_filter, List.mem_toFinset, not_and]; intro _ h7
    exact absurd (List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩) h7

/-- an order with small borders gives a path decomposition -/
lemma decomp_of_order (hsym : ∀ a b, Adj a b → Adj b a) (l : List V) (hl : l.Nodup) (k : ℕ)
    (hk : ∀ j < l.length, #(border Adj l.toFinset (l.take (j+1)).toFinset) ≤ k) : HasPathDecomp Adj l.toFinset k := by
  classical
  let B : ℕ → Finset V := fun j => if h : j < l.length then insert l[j] (border Adj l.toFinset (l.take (j+1)).toFinset) else ∅
  have hB : ∀ j (h : j < l.length), B j = insert l[j] (border Adj l.toFinset (l.take (j+1)).toFinset) := fun j h => by simp [B, h]
  have htake : ∀ m q (hm : m < l.length), l[m] ∈ l.take (q+1) ↔ m ≤ q := fun m q hm => by
    constructor
    · intro h; obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
      rw [List.length_take] at hi; rw [List.getElem_take] at he
      have := (List.Nodup.getElem_inj_iff hl).mp he; omega
    · intro h; exact List.mem_iff_getElem.mpr ⟨m, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  have hbd : ∀ m q (hm : m < l.length), l[m] ∈ border Adj l.toFinset (l.take (q+1)).toFinset ↔ q < m ∧ ∃ d ∈ l.take (q+1), Adj d l[m] := fun m q hm => by
    simp only [border, mem_filter, List.mem_toFinset, htake m q hm, List.getElem_mem, true_and, not_le]
  have hBm : ∀ m q (hm : m < l.length) (hq : q < l.length), l[m] ∈ B q ↔ m = q ∨ (q < m ∧ ∃ d ∈ l.take (q+1), Adj d l[m]) := fun m q hm hq => by
    rw [hB q hq, mem_insert, hbd m q hm, List.Nodup.getElem_inj_iff hl]
  refine ⟨l.length, B, fun a ha => ?_, fun a ha b hb hab => ?_, fun i j q hij hjq hq a hai haq => ?_, fun i hi => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
    exact ⟨m, hm, (hBm m m hm hm).mpr (Or.inl rfl)⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb)
    rcases lt_trichotomy m q with h | h | h
    · exact ⟨m, hm, (hBm m m hm hm).mpr (Or.inl rfl), (hBm q m hq hm).mpr (Or.inr ⟨h, l[m], (htake m m hm).mpr le_rfl, hab⟩)⟩
    · subst h; exact ⟨m, hm, (hBm m m hm hm).mpr (Or.inl rfl), (hBm m m hm hm).mpr (Or.inl rfl)⟩
    · exact ⟨q, hq, (hBm m q hm hq).mpr (Or.inr ⟨h, l[q], (htake q q hq).mpr le_rfl, hsym _ _ hab⟩), (hBm q q hq hq).mpr (Or.inl rfl)⟩
  · have hi : i < l.length := by omega
    have hj : j < l.length := by omega
    have hal : a ∈ l := by
      rw [hB i hi, mem_insert] at hai; rcases hai with rfl | hai
      · exact List.getElem_mem hi
      · simp only [border, mem_filter, List.mem_toFinset] at hai; exact hai.1
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hal
    rw [hBm m i hm hi] at hai; rw [hBm m q hm hq] at haq; rw [hBm m j hm hj]
    have hmq : q ≤ m := by rcases haq with h | h <;> omega
    rcases hai with h | ⟨h, d, hd, hA⟩
    · left; omega
    · rcases Nat.lt_or_ge j m with h5 | h5
      · right; refine ⟨h5, d, ?_, hA⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hd)
        rw [htake c i hc] at hd; rw [htake c j hc]; omega
      · left; omega
  · rw [hB i hi]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hk i hi))

lemma border_insert (N D : Finset V) : border Adj (insert v N) D ⊆ insert v (border Adj N D) := fun a ha => by
  simp only [border, mem_insert, mem_filter] at ha ⊢; tauto
/-- **Proposition 5, third part.** Some order needs at most `3 + pw(G[N_1])` qubits. -/
theorem register_upper (N1 : Finset V) (v : V) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = N1 ∧ peak Adj (insert v N1) l ≤ 3 + pw Adj N1 := by
  obtain ⟨l, h1, h2, h3⟩ := order_of_decomp N1 _ (pw_exists Adj N1)
  refine ⟨l, h1, h2, max_le (by omega) (Finset.sup_le fun j hj => ?_)⟩
  have h4 := h3 j (by simpa using hj)
  have h5 := (Finset.card_le_card (border_insert (Adj := Adj) (v := v) N1 (l.take (j+1)).toFinset)).trans (Finset.card_insert_le _ _)
  omega
/-- **Proposition 5, fourth part.** If `v` has no neighbour in `N_1`, the smallest number of qubits over all orders is exactly `2 + pw(G[N_1])`. -/
theorem register_exact (hsym : ∀ a b, Adj a b → Adj b a) (N1 : Finset V) (v : V) (hv : ∀ a ∈ N1, ¬ Adj a v) :
    (∃ l : List V, l.Nodup ∧ l.toFinset = N1 ∧ peak Adj (insert v N1) l = 2 + pw Adj N1) ∧
    ∀ l : List V, l.Nodup → l.toFinset = N1 → 2 + pw Adj N1 ≤ peak Adj (insert v N1) l := by
  have hb : ∀ D ⊆ N1, border Adj (insert v N1) D = border Adj N1 D := fun D hD => by
    ext a; simp only [border, mem_insert, mem_filter]
    constructor
    · rintro ⟨rfl | h, h1, d, hd, hA⟩
      · exact absurd hA (hv d (hD hd))
      · exact ⟨h, h1, d, hd, hA⟩
    · rintro ⟨h, h1⟩; exact ⟨Or.inr h, h1⟩
  have htk : ∀ (l : List V) j, l.toFinset = N1 → (l.take j).toFinset ⊆ N1 := fun l j hl a ha => by
    rw [← hl, List.mem_toFinset]; exact List.mem_of_mem_take (List.mem_toFinset.mp ha)
  have low : ∀ l : List V, l.Nodup → l.toFinset = N1 → 2 + pw Adj N1 ≤ peak Adj (insert v N1) l := fun l h1 h2 => by
    set q := peak Adj (insert v N1) l with hq
    have h2q : 2 ≤ q := le_max_left _ _
    have hd : HasPathDecomp Adj N1 (q - 2) := by
      rw [← h2]; refine decomp_of_order hsym l h1 _ fun j hj => ?_
      have h5 : 2 + #(border Adj (insert v N1) (l.take (j+1)).toFinset) ≤ q :=
        (Finset.le_sup (f := fun j => 2 + #(border Adj (insert v N1) (l.take (j+1)).toFinset)) (by simpa using hj)).trans (le_max_right _ _)
      rw [hb _ (htk l _ h2)] at h5; rw [h2]; omega
    have : pw Adj N1 ≤ q - 2 := Nat.sInf_le hd
    omega
  obtain ⟨l, h1, h2, h3⟩ := order_of_decomp N1 _ (pw_exists Adj N1)
  refine ⟨⟨l, h1, h2, le_antisymm (max_le (by omega) (Finset.sup_le fun j hj => ?_)) (low l h1 h2)⟩, low⟩
  have h4 := h3 j (by simpa using hj)
  rw [hb _ (htk l _ h2)]; omega

end QAOA

#print axioms QAOA.markov_le_deletion
#print axioms QAOA.markov_small
#print axioms QAOA.markov_last_mixer
#print axioms QAOA.deletion_last_mixer
#print axioms QAOA.cut_fraction
#print axioms QAOA.readout_bound
#print axioms QAOA.exact_decomposition
#print axioms QAOA.classical_shell
#print axioms QAOA.schedule_correct
#print axioms QAOA.schedule_width
#print axioms QAOA.register_upper
#print axioms QAOA.register_exact

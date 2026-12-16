/-
Early measurement and truncation of QAOA light cones: formal verification, fourth file.

Theorem and equation numbers refer to the paper. This file links the circuits used in the other files to the definitions in the paper. Main results:
`deferred` (Lemma 2), `reduced_circuit`, `reduced_mixer` (Lemma 1, second statement), `links_after_measurement` (Theorem 3, second statement),
`markov_terms` (Lemma 7: measuring `R` before the first mixer keeps exactly the terms `y = y'` of Theorem 6), `deleted_bits` (after the deletion
of its links a node can be measured from the start, so it is a fair random bit).
-/
module
public import QAOAMore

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

/-! ### Lemma 2 -/
/-- **Lemma 2 (deferred measurement).** -/
theorem deferred (w : V) (A r : Op V) (h : A * Zo w = Zo w * A) : trace (A * r) = trace (A * deph {w} r) := by
  have hz : Zo w * Zo w = (1 : Op V) := by
    rw [Zo, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; rw [← Complex.ofReal_mul, sg_sq]; simp
  have e : deph {w} A = A := by
    rw [deph1_eq, cZ_eq, ← h, mul_assoc, hz, mul_one]; module
  rw [trace_mul_comm A (deph {w} r), trace_deph, e, trace_mul_comm]

/-! ### The reduced circuit (Lemma 1 and Theorem 3) -/
/-- cost layer `k` of the reduced circuit: only links that touch `L_{p-k}` -/
def Wred (W : ℕ → V → V → ℝ) (Adj : V → V → Prop) [DecidableRel Adj] (u v : V) (p k : ℕ) (a b : V) : ℝ :=
  if a ∈ ball Adj u v (p - k) ∨ b ∈ ball Adj u v (p - k) then W k a b else 0
lemma red_model (h : Model W Adj) : Model (Wred W Adj u v p) Adj where
  symm k a b := by simp only [Wred, or_comm (a := a ∈ ball Adj u v (p - k)), h.symm k a b]
  loop k a := by simp only [Wred, h.loop]; split <;> rfl
  adj k a b hab := by simp only [Wred] at hab; split at hab; exacts [h.adj k a b hab, absurd rfl hab]
  adjs := h.adjs
/-- **Lemma 1, second statement, cost layers.** The links that do not touch `L_{p-k}` can be left out of layer `k`, also with the measurements of Theorem 3. -/
theorem reduced_circuit (h : Model W Adj) (E : ℕ → Finset V) (hE : ∀ k, k < p → ∀ a ∈ E k, a ∉ ball Adj u v (p - k - 1)) (hEp : E p = ∅) :
    cutProb (Wred W Adj u v p) β T E p u v = cutProb W β T E p u v := by
  rw [early_measurement (red_model h) E hE hEp, early_measurement h E hE hEp]
  exact cutProb_local h (red_model h).symm (fun k _ _ a b ha => by simp [Wred, ha]) T
/-- **Lemma 1, second statement, mixers.** On the observable after layer `p - i` the mixers on `L_i` do the same as all mixers. -/
theorem reduced_mixer (h : Model W Adj) (i : ℕ) (b : ℝ) :
    cM b (obs W β T p (cP u v) i) = star (mixS (ball Adj u v i) b) * obs W β T p (cP u v) i * mixS (ball Adj u v i) b := by
  rw [cM_cms b (ball Adj u v i).toList (Finset.nodup_toList _) _ fun a ha => support h.symm h.loop h.adj (fun a ha => triv_cP ha) i a (by simpa using ha),
    cms_mixS _ _ (Finset.nodup_toList _), Finset.toList_toFinset]
/-- **Theorem 3, second statement.** Let `w` have distance at least `r`. After mixer `p - r` the reduced circuit uses `w` only in cost layer `p - r + 1`,
through links to `L_{r-1}`. -/
theorem links_after_measurement (h : Model W Adj) {w a : V} {r k : ℕ} (hr : 1 ≤ r) (hrp : r ≤ p) (hw : w ∉ ball Adj u v (r - 1)) (hk : p - r < k) (hkp : k ≤ p)
    (hne : Wred W Adj u v p k w a ≠ 0) : k = p - r + 1 ∧ a ∈ ball Adj u v (r - 1) := by
  have h1 : w ∉ ball Adj u v (p - k) := fun hh => hw (ball_mono (by omega) hh)
  simp only [Wred, h1, false_or] at hne
  split at hne
  · rename_i ha
    have h2 := ball_nb h ha (by rwa [h.symm k a w])
    have h3 : r - 1 < p - k + 1 := by by_contra hn; exact hw (ball_mono (by omega) h2)
    have h4 : k = p - r + 1 := by omega
    exact ⟨h4, by rwa [show p - k = r - 1 by omega] at ha⟩
  · exact absurd rfl hne

/-! ### The deletion rule: a node without links is a random bit -/
/-- measurements right after mixers that the observables do not notice change nothing -/
lemma insert_measure (E : ℕ → Finset V) (hE : ∀ i, i ≤ p → ∀ a ∈ E (p - i), ∀ x y, x a ≠ y a → obs W β T p (cutP u v) i x y = 0) :
    cutProb W β T E p u v = cutProb W β T (fun _ => ∅) p u v := by
  have hd : ∀ (R : Finset V) (A : Op V), (∀ a ∈ R, ∀ x y, x a ≠ y a → A x y = 0) → deph R A = A := fun R A hR => by
    ext x y; simp only [deph]; split
    · rfl
    · rename_i hn; push Not at hn; obtain ⟨a, ha, hxy⟩ := hn; exact (hR a ha x y hxy).symm
  have key : ∀ i, i ≤ p → trace (rho W β T E (p - i) * obs W β T p (cutP u v) i) = cutProb W β T E p u v := by
    intro i; induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega), obs]
      have h1 := hE i (by omega)
      obtain ⟨j, hj⟩ : ∃ j, p - i = j + 1 := ⟨p - i - 1, by omega⟩
      rw [hj] at h1 ⊢
      rw [show p - (i + 1) = j by omega, ← trace_layer, rho, trace_deph, hd _ _ h1]
  have h0 := key p le_rfl
  have h2 := hE p le_rfl
  rw [Nat.sub_self] at h0 h2
  have h1 := phi_obs (W := W) (β := β) (T := T) (P := cutP u v) (p := p) p le_rfl
  rw [← h0, rho, trace_deph, hd _ _ h2, cutProb, ← phi_eq_trace, ← h1, Nat.sub_self, phi_eq_trace, rho, deph_empty]
/-- **The deletion rule.** If the links of `w ∈ R` are deleted from all cost layers after layer `s w`, then `w` can be measured after every mixer `k ≥ s w - 1`.
For `s w ≤ 1` this includes the initial state (`k = 0`), where the outcome is a fair random bit. -/
theorem deleted_bits (h : Model W Adj) (R : Finset V) (s : V → ℕ) (hw : ∀ w ∈ R, w ∉ ball Adj u v 0) :
    cutProb (del W fun k => R.filter fun w => s w < k) β T (fun k => R.filter fun w => s w ≤ k + 1) p u v
      = cutProb (del W fun k => R.filter fun w => s w < k) β T (fun _ => ∅) p u v := by
  set D := del W fun k => R.filter fun w => s w < k with hD
  have hM : Model D Adj := del_model h _
  have hs : ∀ a, a ∉ ball Adj u v 0 → Triv a (cutP u v) := fun a ha => by
    have h1 := triv_cP (Adj := Adj) ha
    have e : cutP u v = cP u v + (1/2 : ℂ) • 1 := by simp [cP]
    refine ⟨fun x y hxy => diagonal_apply_ne _ fun h' => hxy (by rw [h']), ?_⟩
    rw [e]; ext x y
    have h2 := congrFun (congrFun h1.2 x) y
    simp only [cX, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, flip_inj] at h2 ⊢; rw [h2]
  have ht : ∀ w ∈ R, ∀ i, i ≤ p → s w ≤ p - i → Triv w (obs D β T p (cutP u v) i) := by
    intro w hwR i; induction i with
    | zero => intro _ _; exact hs w (hw w hwR)
    | succ i ih =>
      intro hi hsw
      refine triv_cD _ (hM.symm _) (hM.loop _) (triv_deph (triv_cM (ih (by omega) (by omega)) _) _) fun b hb => ?_
      refine absurd ?_ hb
      simp only [hD, del, mem_filter]; exact ite_eq_left (Or.inl ⟨hwR, by omega⟩)
  refine insert_measure _ fun i hi a ha x y hxy => ?_
  obtain ⟨haR, hsa⟩ := mem_filter.mp ha
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact (hs a (hw a haR)).1 x y hxy
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h1 := ht a haR j (by omega) (by omega)
    rw [obs, step, cD_apply, show bk β T (p - j) (obs D β T p (cutP u v) j) x y = 0 from (triv_deph (triv_cM h1 _) _).1 x y hxy, mul_zero]

/-! ### Lemma 7: the Markov rule keeps the terms `y = y'` -/
/-- phases of the layers, with an extra phase `χ` in layer 1 that depends on the bits of `R` -/
def Th {R : Finset V} (W : ℕ → V → V → ℝ) (χ : (R → Bool) → ℝ) (k : ℕ) (x : V → Bool) : ℝ := phase (W k) x + if k = 1 then χ (fun w => x w) else 0
/-- a constant phase in layer 1 is a global phase of the state -/
lemma stateV_shift {K : Type*} [Fintype K] [DecidableEq K] (θ θ' : ℕ → (K → Bool) → ℝ) (β : ℕ → ℝ) (c : ℝ) (h1 : ∀ y, θ' 1 y = θ 1 y + c) (h2 : ∀ k, 2 ≤ k → θ' k = θ k)
    (k : ℕ) (x : K → Bool) : stateV θ' β (k+1) x = Complex.exp (Complex.I * c) * stateV θ β (k+1) x := by
  induction k generalizing x with
  | zero =>
    rw [stateV_succ, stateV_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [zero_add, h1, Complex.ofReal_add, mul_add, Complex.exp_add]; simp only [stateV]; ring
  | succ k ih =>
    rw [stateV_succ, stateV_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ih, h2 (k+1+1) (by omega)]; ring

lemma split_phase (K R Q : Finset V) (χ : (R → Bool) → ℝ) (hKR : ∀ b ∈ R, b ∉ K) (hQ : ∀ b ∈ Q, b ∉ K ∧ b ∉ R) {W' : ℕ → V → V → ℝ} (hs' : ∀ k a b, W' k a b = W' k b a) (hp : 1 ≤ p)
    (h1 : ∀ a b, W' 1 a b ≠ 0 → a ∈ K ∨ a ∈ R ∨ a ∈ Q) (h2 : ∀ a b, W' 2 a b ≠ 0 → a ∈ K ∨ a ∈ R) (h3 : ∀ k, 3 ≤ k → ∀ a b, W' k a b ≠ 0 → a ∈ K) (hu : u ∈ K) (hv : v ∈ K) :
    (∑ x : V → Bool, if x u ≠ x v then star (stateV (Th W' χ) β p x) * stateV (Th W' χ) β p x else 0) = 1 / 2 ^ #Q * ∑ s, ∑ x : R → Bool, ∑ y' : R → Bool, ∑ y : R → Bool,
      (∏ w, star (amp (β 1) (x w) (y' w)) * amp (β 1) (x w) (y w)) * ∑ a : K → Bool, if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then
        star (Complex.exp (Complex.I * χ y') * Phi W' β p K R Q s y' x a) * (Complex.exp (Complex.I * χ y) * Phi W' β p K R Q s y x a) else 0 := by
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
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ → (K ⊕ (R ⊕ (Q ⊕ O)) → Bool) → ℝ, ∀ k z, θ k z = Th W' χ k (z ∘ e.symm) := ⟨_, fun _ _ => rfl⟩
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
  have p1 : ∀ a y s o, θ 1 (Sum.elim a (Sum.elim y (Sum.elim s o))) = phase (W' 1) (cfg K R Q a y s) + χ y := fun a y s o => by
    have : ∀ b, (b ∈ K ∨ b ∈ R ∨ b ∈ Q) → (Sum.elim a (Sum.elim y (Sum.elim s o)) ∘ e.symm) b = cfg K R Q a y s b := by
      rintro b (hb | hb | hb)
      · rw [wK _ _ b hb]; simp [cfg, hb]
      · rw [wR _ _ _ b hb]; simp [cfg, hb, hKR b hb]
      · rw [wS _ _ _ _ b hb]; simp [cfg, hb, (hQ b hb).1, (hQ b hb).2]
    rw [hθ, Th, ite_eq_left rfl, phase_congr fun c d hcd => ⟨this c (h1 c d hcd), this d (h1 d c (both hcd))⟩]
    congr 2; funext w; exact wR _ _ _ w w.2
  have p2 : ∀ a x c s, θ 2 (Sum.elim a (Sum.elim x c)) = phase (W' 2) (cfg K R Q a x s) := fun a x c s => by
    have : ∀ b, (b ∈ K ∨ b ∈ R) → (Sum.elim a (Sum.elim x c) ∘ e.symm) b = cfg K R Q a x s b := by
      rintro b (hb | hb)
      · rw [wK _ _ b hb]; simp [cfg, hb]
      · rw [wR _ _ _ b hb]; simp [cfg, hb, hKR b hb]
    rw [hθ, Th, ite_eq_right (by norm_num), add_zero]; exact phase_congr fun c d hcd => ⟨this c (h2 c d hcd), this d (h2 d c (both hcd))⟩
  have p3 : ∀ k, 3 ≤ k → ∀ a c x s, θ k (Sum.elim a c) = phase (W' k) (cfg K R Q a x s) := fun k hk a c x s => by
    have : ∀ b, b ∈ K → (Sum.elim a c ∘ e.symm) b = cfg K R Q a x s b := fun b hb => by rw [wK _ _ b hb]; simp [cfg, hb]
    rw [hθ, Th, ite_eq_right (by omega), add_zero]; exact phase_congr fun c d hcd => ⟨this c (h3 k hk c d hcd), this d (h3 k hk d c (both hcd))⟩
  -- rename the qubits
  have e1 : ∀ z : K ⊕ (R ⊕ (Q ⊕ O)) → Bool, stateV (Th W' χ) β p (z ∘ e.symm) = stateV θ β p z := fun z => by
    have h5 := stateV_reindex e (Th W' χ) β p (z ∘ e.symm)
    have h6 : (z ∘ e.symm) ∘ e = z := by ext j; simp
    have h7 : θ = fun k y => Th W' χ k (y ∘ e.symm) := by funext k y; exact hθ k y
    rw [← h5, h6, h7]
  rw [← Equiv.sum_comp (Equiv.arrowCongr e (Equiv.refl Bool))]
  have e2 : ∀ z : K ⊕ (R ⊕ (Q ⊕ O)) → Bool, (Equiv.arrowCongr e (Equiv.refl Bool)) z = z ∘ e.symm := fun z => by ext a; simp [Equiv.arrowCongr]
  obtain ⟨s0, hs0⟩ : ∃ s0 : Q ⊕ O → Bool, s0 = fun _ => false := ⟨_, rfl⟩
  have hfin := split_sum θ β (fun a x s s' => by rw [p2 a x s (fun _ => false), p2 a x s' (fun _ => false)])
    (fun k hk a c c' => by rw [p3 k hk a c (fun _ => false) (fun _ => false), p3 k hk a c' (fun _ => false) (fun _ => false)])
    p hp (fun a => if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then 1 else 0) s0
  have e3 : (∑ z, if (Equiv.arrowCongr e (Equiv.refl Bool)) z u ≠ (Equiv.arrowCongr e (Equiv.refl Bool)) z v then
        star (stateV (Th W' χ) β p ((Equiv.arrowCongr e (Equiv.refl Bool)) z)) * stateV (Th W' χ) β p ((Equiv.arrowCongr e (Equiv.refl Bool)) z) else 0)
      = ∑ a : K → Bool, ∑ c, (if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then (1 : ℂ) else 0) * (star (stateV θ β p (Sum.elim a c)) * stateV θ β p (Sum.elim a c)) := by
    rw [sum_join]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [e2, e1, wK _ _ u hu, wK _ _ v hv]; split <;> simp
  rw [e3, hfin, sum_join]
  -- the states do not depend on the bits of the rest
  have e4 : ∀ y s o x a, stateV (th θ (Sum.elim y (Sum.elim s o)) (Sum.elim x s0)) β p a = Complex.exp (Complex.I * χ y) * Phi W' β p K R Q s y x a := fun y s o x a => by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    refine stateV_shift _ _ β _ (fun a => ?_) (fun k hk => ?_) q a
    · simp only [th, ite_true]; exact p1 a y s o
    · funext a; simp only [th, show ¬ k = 1 by omega, ite_false]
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

/-- the weights of Theorem 6 agree with the circuit where it matters and use only the stated links -/
lemma W6_props (h : Model W Adj) (hp : 2 ≤ p) (R : Finset V) (hR : R ⊆ ball Adj u v (p - 1) \ ball Adj u v (p - 2)) :
    (∀ k a b, W6 W Adj u v p R k a b = W6 W Adj u v p R k b a) ∧ (∀ k, 1 ≤ k → k ≤ p → ∀ a b, a ∈ ball Adj u v (p - k) → W6 W Adj u v p R k a b = W k a b)
      ∧ (∀ a b, W6 W Adj u v p R 1 a b ≠ 0 → a ∈ ball Adj u v p) ∧ (∀ a b, W6 W Adj u v p R 2 a b ≠ 0 → a ∈ ball Adj u v (p - 1))
      ∧ ∀ k, 3 ≤ k → ∀ a b, W6 W Adj u v p R k a b ≠ 0 → a ∈ ball Adj u v (p - 1) \ R := by
  have hnR : ∀ a, a ∈ ball Adj u v (p - 2) → a ∉ R := fun a ha hh => (mem_sdiff.mp (hR hh)).2 ha
  refine ⟨fun k a b => ?_, fun k hk1 hkp a b ha => ?_, fun a b hab => ?_, fun a b hab => ?_, fun k hk a b hab => ?_⟩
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

/-- phase `π` for every node of `F` with bit 1: the sign of `∏_{w ∈ F} Z_w` -/
def chi {R : Finset V} (F : Finset R) (y : R → Bool) : ℝ := Real.pi * ∑ w ∈ F, if y w then 1 else 0
lemma exp_chi {R : Finset V} (F : Finset R) (y : R → Bool) : Complex.exp (Complex.I * chi F y) = ∏ w ∈ F, (sg (y w) : ℂ) := by
  rw [chi]; push_cast; rw [Finset.mul_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun w _ => ?_
  cases y w
  · simp [sg]
  · simp only [ite_true, sg]; push_cast; rw [mul_one, mul_comm, Complex.exp_pi_mul_I]
lemma star_exp_chi {R : Finset V} (F : Finset R) (y : R → Bool) : star (Complex.exp (Complex.I * chi F y)) = ∏ w ∈ F, (sg (y w) : ℂ) := by
  rw [exp_chi, star_prod]; simp
/-- the average of the signs over all `F` is 1 if the bits agree and 0 otherwise -/
lemma avg_sign {R : Finset V} (y y' : R → Bool) :
    ∑ F : Finset R, star (Complex.exp (Complex.I * chi F y')) * Complex.exp (Complex.I * chi F y) = if y' = y then 2 ^ #R else 0 := by
  have e : ∀ F : Finset R, star (Complex.exp (Complex.I * chi F y')) * Complex.exp (Complex.I * chi F y) = ∏ w ∈ F, ((sg (y' w) : ℂ) * sg (y w)) := fun F => by
    rw [star_exp_chi, exp_chi, Finset.prod_mul_distrib]
  simp only [e]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split
  · rename_i h; subst h
    have : ∀ w, (1 : ℂ) + sg (y' w) * sg (y' w) = 2 := fun w => by rw [← Complex.ofReal_mul, sg_sq]; norm_num
    simp [this]
  · rename_i h
    obtain ⟨w, hw⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (mem_univ w) ?_
    revert hw; cases y' w <;> cases y w <;> simp [sg]

/-- the measured state is the average of pure states with random signs on `R` -/
lemma rho_signs (W : ℕ → V → V → ℝ) (β : ℕ → ℝ) (R : Finset V) (k : ℕ) (x y : V → Bool) :
    rho W β (fun k => if k = 1 then R else ∅) (fun _ => ∅) (k+1) x y
      = 1 / 2 ^ #R * ∑ F : Finset R, stateV (Th W (chi F)) β (k+1) x * star (stateV (Th W (chi F)) β (k+1) y) := by
  have conj : ∀ (φ : (V → Bool) → ℝ) (r : Op V) (a b), (cost φ * r * star (cost φ)) a b = Complex.exp (Complex.I * φ a) * r a b * star (Complex.exp (Complex.I * φ b)) := fun φ r a b => by
    rw [cost, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal, diagonal_mul]; rfl
  -- one layer, given the entries before the mixer
  have layer : ∀ (k : ℕ) (M : Op V) (g : Finset R → (V → Bool) → ℂ), (∀ a b, M a b = 1 / 2 ^ #R * ∑ F : Finset R, g F a * star (g F b)) → ∀ x y,
      (mixer (β (k+1)) * M * star (mixer (β (k+1))) : Op V) x y = 1 / 2 ^ #R * ∑ F : Finset R, (∑ a, mixer (β (k+1)) x a * g F a) * star (∑ b, mixer (β (k+1)) y b * g F b) := fun k M g hM x y => by
    have e1 : ∀ F : Finset R, (∑ a, mixer (β (k+1)) x a * g F a) * star (∑ b, mixer (β (k+1)) y b * g F b)
        = ∑ b, ∑ a, mixer (β (k+1)) x a * (g F a * star (g F b)) * star (mixer (β (k+1)) y b) := fun F => by
      rw [star_sum, Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [star_mul']; ring
    simp only [e1]
    rw [Finset.sum_comm, Finset.mul_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hM, Matrix.star_apply, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  induction k generalizing x y with
  | zero =>
    rw [rho, deph_empty]
    refine layer 0 _ (fun F a => Complex.exp (Complex.I * Th W (chi F) 1 a) * stateV (Th W (chi F)) β 0 a) (fun a b => ?_) x y
    have e2 : ∀ F : Finset R, Complex.exp (Complex.I * Th W (chi F) 1 a) * stateV (Th W (chi F)) β 0 a * star (Complex.exp (Complex.I * Th W (chi F) 1 b) * stateV (Th W (chi F)) β 0 b)
        = (Complex.exp (Complex.I * phase (W 1) a) * (1 / 2 ^ Fintype.card V) * star (Complex.exp (Complex.I * phase (W 1) b)))
          * (star (Complex.exp (Complex.I * chi F (fun w : R => b w))) * Complex.exp (Complex.I * chi F (fun w : R => a w))) := fun F => by
      simp only [Th, ite_true, stateV, Complex.ofReal_add, mul_add, Complex.exp_add, star_mul']
      rw [← inv_sqrt_sq]; simp only [RCLike.star_def, Complex.conj_ofReal]; ring
    simp only [e2]
    rw [← Finset.mul_sum, avg_sign]
    simp only [zero_add, deph, ite_true]
    rw [conj, rho, deph_empty, plusState]
    have e3 : ((fun w : R => b w) = fun w : R => a w) ↔ ∀ w ∈ R, a w = b w := by
      rw [funext_iff]; exact ⟨fun hh w hw => (hh ⟨w, hw⟩).symm, fun hh w => (hh w w.2).symm⟩
    simp only [e3]
    split
    · field_simp
    · simp
  | succ k ih =>
    rw [rho, deph_empty, ite_eq_right (by omega), deph_empty]
    refine layer (k+1) _ (fun F a => Complex.exp (Complex.I * Th W (chi F) (k+1+1) a) * stateV (Th W (chi F)) β (k+1) a) (fun a b => ?_) x y
    rw [conj, ih, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp only [Th, show ¬ k + 1 + 1 = 1 by omega, ite_false, add_zero, star_mul']; ring

/-- **Lemma 7, first statement.** Measuring the nodes of `R` between cost layer 1 and mixer 1 gives exactly the terms `y = y'` of Theorem 6, with weights
`|a_{xy}|²`. This is the Markov rule of Section 4. -/
theorem markov_terms (h : Model W Adj) (hp : 2 ≤ p) (R : Finset V) (hR : R ⊆ ball Adj u v (p - 1) \ ball Adj u v (p - 2))
    (hu : u ∈ ball Adj u v (p - 1) \ R) (hv : v ∈ ball Adj u v (p - 1) \ R) :
    cutProb W β (fun k => if k = 1 then R else ∅) (fun _ => ∅) p u v = 1 / 2 ^ #(ball Adj u v p \ ball Adj u v (p - 1)) * ∑ s, ∑ x : R → Bool, ∑ y : R → Bool,
      (∏ w, star (amp (β 1) (x w) (y w)) * amp (β 1) (x w) (y w)) * ∑ a : ↥(ball Adj u v (p - 1) \ R) → Bool, if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then
        star (Phi (W6 W Adj u v p R) β p (ball Adj u v (p - 1) \ R) R (ball Adj u v p \ ball Adj u v (p - 1)) s y x a)
          * Phi (W6 W Adj u v p R) β p (ball Adj u v (p - 1) \ R) R (ball Adj u v p \ ball Adj u v (p - 1)) s y x a else 0 := by
  have hR1 : ∀ a ∈ R, a ∈ ball Adj u v (p - 1) := fun a ha => (mem_sdiff.mp (hR ha)).1
  obtain ⟨hs', hag, h1, h2, h3⟩ := W6_props h hp R hR
  rw [← cutProb_local h hs' hag]
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have e1 : cutProb (W6 W Adj u v p R) β (fun k => if k = 1 then R else ∅) (fun _ => ∅) p u v
      = 1 / 2 ^ #R * ∑ F : Finset R, ∑ x : V → Bool, if x u ≠ x v then star (stateV (Th (W6 W Adj u v p R) (chi F)) β p x) * stateV (Th (W6 W Adj u v p R) (chi F)) β p x else 0 := by
    generalize W6 W Adj u v p R = W'
    rw [cutProb, Matrix.trace, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, cutP, mul_diagonal, hq, rho_signs]
    split
    · rw [mul_one]; exact congrArg _ (Finset.sum_congr rfl fun F _ => mul_comm _ _)
    · simp
  rw [e1]
  have e2 := fun F : Finset R => split_phase (β := β) (p := p) (ball Adj u v (p - 1) \ R) R (ball Adj u v p \ ball Adj u v (p - 1)) (chi F)
    (fun b hb hh => (mem_sdiff.mp hh).2 hb) (fun b hb => ⟨fun hh => (mem_sdiff.mp hb).2 (mem_sdiff.mp hh).1, fun hh => (mem_sdiff.mp hb).2 (hR1 b hh)⟩) hs' (by omega)
    (fun a b hab => by have := h1 a b hab; simp only [mem_sdiff]; tauto) (fun a b hab => by have := h2 a b hab; simp only [mem_sdiff]; tauto) h3 hu hv
  simp only [e2]
  rw [← Finset.mul_sum, mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  generalize Phi (W6 W Adj u v p R) β p (ball Adj u v (p - 1) \ R) R (ball Adj u v p \ ball Adj u v (p - 1)) s = Φ
  have e3 : ∀ y : R → Bool, (∑ F : Finset R, (∏ w, star (amp (β 1) (x w) (y' w)) * amp (β 1) (x w) (y w)) * ∑ a : ↥(ball Adj u v (p - 1) \ R) → Bool, if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then
        star (Complex.exp (Complex.I * chi F y') * Φ y' x a) * (Complex.exp (Complex.I * chi F y) * Φ y x a) else 0)
      = (if y' = y then 2 ^ #R else 0) * ((∏ w, star (amp (β 1) (x w) (y' w)) * amp (β 1) (x w) (y w)) * ∑ a : ↥(ball Adj u v (p - 1) \ R) → Bool, if a ⟨u, hu⟩ ≠ a ⟨v, hv⟩ then
        star (Φ y' x a) * Φ y x a else 0) := fun y => by
    rw [← avg_sign, Finset.sum_mul]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [mul_left_comm]; refine congrArg _ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split
    · rw [star_mul']; ring
    · rw [mul_zero]
  simp only [e3, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true]
  rw [← mul_assoc]; rw [show (1 : ℂ) / 2 ^ #R * 2 ^ #R = 1 by field_simp, one_mul]

end QAOA

#print axioms QAOA.deferred
#print axioms QAOA.reduced_circuit
#print axioms QAOA.reduced_mixer
#print axioms QAOA.links_after_measurement
#print axioms QAOA.deleted_bits
#print axioms QAOA.markov_terms

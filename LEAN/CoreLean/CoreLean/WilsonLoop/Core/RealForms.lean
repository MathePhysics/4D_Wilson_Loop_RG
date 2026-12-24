module

public import CoreLean.WilsonLoop.Core.PairInvariance

@[expose] public section

/-!
# The continuation from the real forms, and the invariance of the potentials at a real pair

The terms of a density are invariant under gauge transformations at real arguments (`def:other-terms`), while the potentials evaluate
them at the complex forms `𝓗°(s)`. Two functions which are holomorphic at the forms with small numbers and agree at the real ones
agree at all of them.

* `fieldBounds_gauge`: the numbers of a form are invariant.
* `eq_of_real_guarded`: the continuation, with a second set on which the numbers are smaller by a factor `E`.
* `PairTerm.pairFn_gauge`: the invariance of a term along the moved pairs over a real pair.
* `PairPotSetting.pairPot_gauge_real`: `prop:r-potentials-pairs`(i), the invariance at a real pair, from the invariance of the terms at
  real pairs.
-/

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {V : Config N (SequenceAverages.N0 S)}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The numbers of a form are invariant** under a gauge transformation with values in `G` of the form and the gauge field. -/
theorem fieldBounds_gauge {X : Set (Tor (ellT S.L S.mT))} (hu : ∀ x, u x ∈ G.carrier) {β h : ℝ}
    {H : Form1 N (SequenceAverages.N0 S)} (hF : FieldBounds S X n V β h H) : FieldBounds S X n (V.gauge u) β h (AdF1 u H) := by
  have hg : ∀ i y, Transports.gradU (aC S) (V.gauge u) (AdF1 u H) i y = Ad (u y) (Transports.gradU (aC S) V H i y) := fun i y =>
    congrFun (Dfw_gauge (aC S) V u i.1 (H i.2)) y
  have hs := Lattices.sp_pos (k := S.k) S.Lpos n
  have h0 : 0 ≤ h := hF.nonneg
  refine ⟨?_, ?_, ?_⟩
  · have e : sup1On S X (AdF1 u H) = sup1On S X H := by
      unfold sup1On
      exact congrArg _ (funext fun q => SmallPlaquettes.norm_Ad_unitary G (hu q.2) _)
    rw [e]; exact hF.sup
  · have e : supGradOn S X (V.gauge u) (AdF1 u H) = supGradOn S X V H := by
      unfold supGradOn
      exact congrArg _ (funext fun q => by rw [hg]; exact SmallPlaquettes.norm_Ad_unitary G (hu q.2.2) _)
    rw [e]; exact hF.grad
  · rw [mul_comm, ← le_div_iff₀ (pow_pos hs 2)]
    refine (holderNormOn_le_iff (by positivity)).2 fun q x x' γ hbox hne hd hγ => ?_
    have h1 := (holderNormOn_le_iff (by positivity)).1 ((le_div_iff₀' (pow_pos hs 2)).2 hF.holder) q x x' γ hbox hne hd hγ
    have he : endpt x γ = x' := by rw [SFBounds.endpt_eq_pend]; exact hγ.2.1
    have hh : (V.gauge u).hol γ = u x * V.hol γ * (u x')⁻¹ := by
      have := RegularAverages.hol_gauge V u γ x (SFBounds.chain_of_isPath γ x hγ.1)
      rw [he] at this; exact this
    have e : Ad ((V.gauge u).hol γ) (Transports.gradU (aC S) (V.gauge u) (AdF1 u H) q x') -
        Transports.gradU (aC S) (V.gauge u) (AdF1 u H) q x =
          Ad (u x) (Ad (V.hol γ) (Transports.gradU (aC S) V H q x') - Transports.gradU (aC S) V H q x) := by
      rw [hg, hg, hh, Ad_gauge, Ad_sub]
    rw [e, SmallPlaquettes.norm_Ad_unitary G (hu x)]; exact h1

/-- **The continuation from the real forms**: two functions of the forms which are holomorphic at the forms with values in `𝔤^c` whose
numbers on `X` are less than `t_*`, and on `X_s` smaller by the factor `E`, agree there if they agree at the real ones. -/
theorem eq_of_real_guarded {X Xs : Set (Tor (ellT S.L S.mT))} {β ts E : ℝ} (hV : ∀ μ x, V μ x ∈ G.carrier) (hE : 0 < E)
    {Φ₁ Φ₂ : Form1 N (SequenceAverages.N0 S) → ℂ}
    (h₁ : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n V β h H →
      FieldBounds S Xs n V β (h * E) H → AnalyticAt ℂ Φ₁ H)
    (h₂ : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n V β h H →
      FieldBounds S Xs n V β (h * E) H → AnalyticAt ℂ Φ₂ H)
    (hr : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lie) → ∀ h < ts, FieldBounds S X n V β h H →
      FieldBounds S Xs n V β (h * E) H → Φ₁ H = Φ₂ H) (hG : G.LieInput)
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν x, H ν x ∈ G.lieC) {h : ℝ} (hh : h < ts) (hb : FieldBounds S X n V β h H)
    (hbs : FieldBounds S Xs n V β (h * E) H) : Φ₁ H = Φ₂ H := by
  obtain ⟨C₁, hC₁, hC⟩ := exists_fieldBounds_fieldOf hG X n V β
  obtain ⟨C₂, hC₂, hC'⟩ := exists_fieldBounds_fieldOf hG Xs n V β
  obtain ⟨C, hCdef⟩ : ∃ C, C = C₁ + C₂ / E := ⟨_, rfl⟩
  have hq : 0 ≤ C₂ / E := div_nonneg hC₂ hE.le
  have hC0 : 0 ≤ C := by linarith only [hCdef, hC₁, hq]
  have hCE : C₂ ≤ C * E := by
    have h3 := mul_nonneg hC₁ hE.le
    rw [hCdef, add_mul, div_mul_cancel₀ _ hE.ne']; linarith only [h3]
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set (FIdx hG S → ℂ), ∀ w, w ∈ Ω ↔ ∃ h < ts, FieldBounds S X n V β h (fieldOf hG S w) ∧
      FieldBounds S Xs n V β (h * E) (fieldOf hG S w) := ⟨{w | _}, fun _ => Iff.rfl⟩
  have ho : IsOpen Ω := by
    refine Metric.isOpen_iff.2 fun w hw => ?_
    obtain ⟨h₁, a1, a2, a3⟩ := (hΩ w).1 hw
    have hC1 : 0 < C + 1 := by linarith only [hC0]
    refine ⟨(ts - h₁) / (C + 1), div_pos (sub_pos.2 a1) hC1, fun w' hw' => (hΩ w').2 ⟨h₁ + C * ‖w' - w‖, ?_, ?_, ?_⟩⟩
    all_goals have hn := norm_nonneg (w' - w)
    · rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hC1] at hw'
      linarith only [hw', hn]
    · have h3 := a2.add ((hC (w' - w)).mono_h (mul_le_mul_of_nonneg_right (show C₁ ≤ C by linarith only [hCdef, hq]) hn))
      rwa [← fieldOf_add, add_sub_cancel] at h3
    · have h3 := a3.add ((hC' (w' - w)).mono_h (mul_le_mul_of_nonneg_right hCE hn))
      rw [← fieldOf_add, add_sub_cancel] at h3
      exact h3.mono_h (le_of_eq (by ring))
  have hc : Convex ℝ Ω := by
    intro w hw w' hw' a b ha hb hab
    obtain ⟨h₁, a1, a2, a3⟩ := (hΩ w).1 hw
    obtain ⟨h₂, b1, b2, b3⟩ := (hΩ w').1 hw'
    have na : ‖(a : ℂ)‖ ≤ a := by rw [Complex.norm_real, Real.norm_of_nonneg ha]
    have nb : ‖(b : ℂ)‖ ≤ b := by rw [Complex.norm_real, Real.norm_of_nonneg hb]
    have e : a • w + b • w' = (a : ℂ) • w + (b : ℂ) • w' := rfl
    refine (hΩ _).2 ⟨a * h₁ + b * h₂, ?_, ?_, ?_⟩
    · have e2 : ts = a * ts + b * ts := by rw [← add_mul, hab, one_mul]
      rw [e2]
      rcases ha.eq_or_lt with h0 | h0
      · have hb1 : b = 1 := by linarith only [hab, h0]
        rw [← h0, hb1, zero_mul, zero_mul, zero_add, zero_add, one_mul, one_mul]; exact b1
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left a1 h0) (mul_le_mul_of_nonneg_left b1.le hb)
    · rw [e, fieldOf_add, fieldOf_smul, fieldOf_smul]
      exact (a2.smul na).add (b2.smul nb)
    · rw [e, fieldOf_add, fieldOf_smul, fieldOf_smul]
      exact ((a3.smul na).add (b3.smul nb)).mono_h (le_of_eq (by ring))
  have hst : ∀ w ∈ Ω, star w ∈ Ω := fun w hw => by
    obtain ⟨h₁, a1, a2, a3⟩ := (hΩ w).1 hw
    exact (hΩ _).2 ⟨h₁, a1, by rw [fieldOf_star]; exact a2.conjTranspose hV, by rw [fieldOf_star]; exact a3.conjTranspose hV⟩
  have han : ∀ w, AnalyticAt ℂ (fun w => fieldOf hG S w) w := fun w =>
    analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun x => analyticAt_fieldOf w ν x
  obtain ⟨w, rfl⟩ := exists_fieldOf (hG := hG) hH
  have h3 := eq_zero_of_real_points ho hc hst (F := fun w => Φ₁ (fieldOf hG S w) - Φ₂ (fieldOf hG S w)) (fun w hw => by
    obtain ⟨h₃, a1, a2, a3⟩ := (hΩ w).1 hw
    exact (AnalyticAt.comp (h₁ _ (fieldOf_mem w) h₃ a1 a2 a3) (han w)).sub
      (AnalyticAt.comp (h₂ _ (fieldOf_mem w) h₃ a1 a2 a3) (han w))) (fun w hw hwr => by
    obtain ⟨h₃, a1, a2, a3⟩ := (hΩ w).1 hw
    exact sub_eq_zero.2 (hr _ (fieldOf_lie hwr) h₃ a1 a2 a3)) ((hΩ w).2 ⟨h, hh, hb, hbs⟩)
  exact sub_eq_zero.1 h3

/-! ### The terms at a real pair -/

/-- The forms of the base have values in `𝔤`. -/
structure BaseForms.IsReal (G : GaugeGroup N) (P : BaseForms N S) : Prop where
  A : ∀ μ x, P.A μ x ∈ G.lie
  K : ∀ μ ν x, P.K μ ν x ∈ G.lie
  ψ : ∀ x, P.ψ x ∈ G.lie
  p : ∀ μ x, P.p μ x ∈ G.lie

omit [NeZero N] in
lemma matLine_zero {M : Mat} (hM : M ∈ G.lie) : matLine M 0 = M := by
  have h : M.conjTranspose = M := (GaugeGroup.mem_lie_iff.1 hM).2
  rw [matLine, h, zero_smul, add_zero, ← two_smul ℂ M, smul_smul]
  norm_num

omit [NeZero N] in
theorem BaseForms.IsReal.line_zero {P : BaseForms N S} (h : P.IsReal G) : P.line 0 = P := by
  obtain ⟨A, K, ψ, p⟩ := P
  have e1 : (fun μ x => matLine (A μ x) 0) = A := funext fun μ => funext fun x => matLine_zero (h.A μ x)
  have e2 : (fun μ ν x => matLine (K μ ν x) 0) = K := funext fun μ => funext fun ν => funext fun x => matLine_zero (h.K μ ν x)
  have e3 : (fun x => matLine (ψ x) 0) = ψ := funext fun x => matLine_zero (h.ψ x)
  have e4 : (fun μ x => matLine (p μ x) 0) = p := funext fun μ => funext fun x => matLine_zero (h.p μ x)
  show BaseForms.mk _ _ _ _ = _
  rw [e1, e2, e3, e4]

/-- The moved pair over a real pair with a real form is real. -/
theorem isRealPair_pairMove {q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} (hq : IsRealPair G q)
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν x, H ν x ∈ G.lie) : IsRealPair G (pairMove hG q H) := by
  have h1 := expMul_mem_carrier (a0 S) hH hq.cfg
  refine ⟨h1, fun μ x => ?_⟩
  show movedSecond S hG q.1 q.2 H 0 μ x ∈ G.lie
  rw [movedSecond_zero, sub_eq_add_neg]
  exact hG.add_mem _ (hq.second μ x) _ (hG.add_mem _ (current_mem_lie hG (a0 S) h1 μ x) _
    (G.neg_mem_lie (current_mem_lie hG (a0 S) hq.cfg μ x)))

/-- The pair moved by `Ad_u𝐇` over a pair which is on `X` the transform by `u` is on `X` the transform of the moved pair. -/
theorem pairMove_gauge {X : Set (Tor (ellT S.L S.mT))} (hu : ∀ x, u x ∈ G.carrier)
    {q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (hcfg : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, q'.1 μ x = q.1.gauge u μ x)
    (hsec : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → q'.2 μ x = Ad (u x) (q.2 μ x)) (H : Form1 N (SequenceAverages.N0 S)) :
    (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (pairMove hG q' (AdF1 u H)).1 μ x = (pairMove hG q H).1.gauge u μ x) ∧
      ∀ μ x, IsInteriorBond S (fineSet S X) μ x → (pairMove hG q' (AdF1 u H)).2 μ x = Ad (u x) ((pairMove hG q H).2 μ x) := by
  have e1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, expMul (aC S) (AdF1 u H) q'.1 μ x = (expMul (aC S) H q.1).gauge u μ x :=
    fun μ x hx => by
      have e : (expMul (aC S) H q.1).gauge u = expMul (aC S) (AdF1 u H) (q.1.gauge u) :=
        (DirectAction.expMul_gauge' (aC S) q.1 H u).symm
      rw [e]
      show expU _ * q'.1 μ x = expU _ * q.1.gauge u μ x
      rw [hcfg μ x hx]
  refine ⟨e1, fun μ x hx => ?_⟩
  show movedSecond S hG q'.1 q'.2 (AdF1 u H) 0 μ x = Ad (u x) (movedSecond S hG q.1 q.2 H 0 μ x)
  rw [movedSecond_zero, movedSecond_zero, hsec μ x hx, current_congr_interior hG e1 hx, current_congr_interior hG hcfg hx,
    current_gauge_of_mem_carrier (aC S) hG _ hu, current_gauge_of_mem_carrier (aC S) hG _ hu, Ad_add, Ad_sub]
  rfl

variable {hn : n ≤ S.k}

/-- **The invariance of a term at real pairs** (`def:other-terms`(i)): it takes the same value at two pairs of `𝔇` which are, on the
domain, transforms of each other by a gauge transformation with values in `G`, one of them being real. -/
def RealInvariant (G : GaugeGroup N) (X : Set (Tor (ellT S.L S.mT)))
    (𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) : Prop :=
  ∀ q ∈ 𝔇, ∀ q' ∈ 𝔇, IsRealPair G q → ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) →
    (∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, q'.1 μ x = q.1.gauge u μ x) →
      (∀ μ x, IsInteriorBond S (fineSet S X) μ x → q'.2 μ x = Ad (u x) (q.2 μ x)) → f q' = f q

/-- **The invariance of a term along the moved pairs over a real pair**: `f(Q'(Ad_u𝐇)) = f(Q(𝐇))` at the complex forms with numbers
less than `t_*`, from the invariance at real pairs. -/
theorem PairTerm.pairFn_gauge {q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} {β : ℝ} {m : MoveNums}
    {i : FinerIdx hn} {P P' : BaseForms N S} {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ ϱ' : ℝ}
    (h : PairTerm hG V q β m i P 𝔇 f ϱ) (h' : PairTerm hG (V.gauge u) q' β m i P' 𝔇 f ϱ') (hP : P.IsReal G) (hP' : P'.IsReal G)
    (hV : ∀ μ x, V μ x ∈ G.carrier) (hu : ∀ x, u x ∈ G.carrier) (hinv : RealInvariant G i.dom 𝔇 f)
    (hcfg : ∀ μ, ∀ x ∈ bondsOf (fineSet S i.dom) μ, q'.1 μ x = q.1.gauge u μ x)
    (hsec : ∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x → q'.2 μ x = Ad (u x) (q.2 μ x))
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν x, H ν x ∈ G.lieC) {t : ℝ} (ht : t < m.ts) (hb : FieldBounds S i.dom n V β t H) :
    pairFn hG q' f (AdF1 u H) = pairFn hG q f H := by
  have hAd : ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ ν x, H ν x ∈ G.lieC) → ∀ ν x, AdF1 u H ν x ∈ G.lieC := fun hH ν x =>
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (hu x)) (hH ν x)
  have han : ∀ H : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) => AdF1 u H) H := fun H =>
    analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun x => by
      have h1 : AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) => H ν) H :=
        analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := H)) ν
      have h2 : AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) => H ν x) H := analyticAt_pi_iff.1 h1 x
      exact SFBounds.Ad_analyticAt analyticAt_const h2
  refine eq_of_real_guarded (X := i.dom) (Xs := i.dom) (β := β) (ts := m.ts) (E := 1) hV one_pos
    (Φ₁ := fun H => pairFn hG q' f (AdF1 u H)) (Φ₂ := pairFn hG q f)
    (fun H hH t ht hb _ => AnalyticAt.comp (g := pairFn hG q' f) (h'.formFam.holo _ (hAd hH) t ht (fieldBounds_gauge hu hb)) (han H))
    (fun H hH t ht hb _ => h.formFam.holo H hH t ht hb) (fun H hH t ht hb _ => ?_) hG hH ht hb (by rw [mul_one]; exact hb)
  have hHc : ∀ ν x, H ν x ∈ G.lieC := fun ν x => GaugeGroup.lie_subset_lieC (hH ν x)
  have hH' : ∀ ν x, AdF1 u H ν x ∈ G.lie := fun ν x => G.Ad_mem_lie (hu x) (hH ν x)
  have e : ∀ {q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} {V : Config N (SequenceAverages.N0 S)}
      {P : BaseForms N S} {ϱ : ℝ} (h : PairTerm hG V q β m i P 𝔇 f ϱ) (_ : P.IsReal G) {H : Form1 N (SequenceAverages.N0 S)}
      (_ : ∀ ν x, H ν x ∈ G.lie), FieldBounds S i.dom n V β t H →
        pairFn hG q f H = f (pairMove hG (P.cfg V, P.second V) H) ∧ pairMove hG (P.cfg V, P.second V) H ∈ 𝔇 := by
    intro q V P ϱ h hP H hH hb
    have h0 := h.fam.mem H hH t ht hb 0 (by simp)
    rw [Complex.ofReal_zero, hP.line_zero] at h0
    exact ⟨by rw [h.pairFn_eq, h.line_I, projF_of_mem fun ν x => GaugeGroup.lie_subset_lieC (hH ν x)], h0⟩
  obtain ⟨e1, d1⟩ := e h hP hH hb
  obtain ⟨e2, d2⟩ := e h' hP' hH' (fieldBounds_gauge hu hb)
  show pairFn hG q' f (AdF1 u H) = _
  rw [e1, e2]
  have hreal : IsRealPair G (P.cfg V, P.second V) := by
    obtain ⟨t, ht, -⟩ := h.nums
    have h1 := ht.line_real hG hV 0
    rw [Complex.ofReal_zero, hP.line_zero] at h1
    exact ⟨h1.1, h1.2⟩
  obtain ⟨g1, g2⟩ := pairMove_gauge (hG := hG) hu (q := (P.cfg V, P.second V)) (q' := (P'.cfg (V.gauge u), P'.second (V.gauge u)))
    (fun μ x hx => by
      show P'.cfg (V.gauge u) μ x = u x * P.cfg V μ x * (u (x + unit _ μ))⁻¹
      rw [← h'.cfg μ x hx, ← h.cfg μ x hx]; exact hcfg μ x hx)
    (fun μ x hx => by
      show P'.second (V.gauge u) μ x = Ad (u x) (P.second V μ x)
      rw [← h'.second μ x hx, ← h.second μ x hx]; exact hsec μ x hx) H
  exact hinv _ d1 _ d2 (isRealPair_pairMove hreal hH) u hu g1 g2

section Potentials

variable {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {O : StepObjs hG rM F hj hmw' hC Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U₁ U' Ug : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v₁ v' vg : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A A₂ : Form1 N (nn (hS S) S.mT S.k n)} {A' : Form1 N (SequenceAverages.N0 S)}
  {α Bb κ η cζ : ℝ} {ϱ : Fin (n + 1) → ℝ} {ϱ' : FinerIdx hj.le → ℝ} {T : Finset (FinerIdx hj.le)} {Y : Finset (scaleGrid S n).Idx}

/-- **`prop:r-potentials-pairs`(i), the invariance at a real pair**: the quadruple `q'` agrees on `Y` with the transform of `q` by a
gauge transformation with values in `G`, and on the domains of the terms its pair is the transform of the pair of `q`; both pairs satisfy
the hypotheses on the terms and are real there; the terms are invariant at real pairs. -/
theorem PairPotSetting.pairPot_gauge_real {m : MoveNums} {P P' : FinerIdx hj.le → BaseForms N S}
    {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
    (h : PairPotSetting O U₁ v₁ g A V A' α T P 𝔇 f m κ Bb η cζ ϱ Y) (hκ : 0 < κp)
    (hterm : ∀ i ∈ T, PairTerm (S := S) hG (V.gauge u) (quadPair (Quad.move U' v')) F.β m i (P' i) (𝔇 i) (f i) (ϱ' i))
    (hd' : ∀ i ∈ T, i.hat ⊆ Y → FieldData O U' v' g A₂ i.hat (Y \ i.hat))
    (hP : ∀ i ∈ T, (P i).IsReal G) (hP' : ∀ i ∈ T, (P' i).IsReal G) (hinv : ∀ i ∈ T, RealInvariant G i.dom (𝔇 i) (f i))
    (hvg : LieCQuad G vg) (hskewg : ∀ μ ν x, vg.2.1 μ ν x = -vg.2.1 ν μ x) (huG : ∀ x, u x ∈ G.carrier)
    (hu : ∀ x, u x ∈ G.complexified) (hg : (Quad.move U₁ v₁).gauge u = Quad.move Ug vg)
    (hEq : (Quad.move Ug vg).EqOn (Quad.move U' v') ((TT).ef ⁻¹' gset S n Y))
    (h16 : ∀ i ∈ T, i.hat ⊆ Y → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ i ∈ T, i.hat ⊆ Y → ∀ b : retainedTripleSetRows (S := TT)
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A₂ b.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val))
    (hcfg : ∀ i ∈ T, i.hat ⊆ Y → ∀ μ, ∀ x ∈ bondsOf (fineSet S i.dom) μ,
      (quadPair (Quad.move U' v')).1 μ x = (quadPair (Quad.move U₁ v₁)).1.gauge u μ x)
    (hsec : ∀ i ∈ T, i.hat ⊆ Y → ∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x →
      (quadPair (Quad.move U' v')).2 μ x = Ad (u x) ((quadPair (Quad.move U₁ v₁)).2 μ x)) :
    layerPot O (Quad.move U' v') g A₂ T (fun i => pairFn hG (quadPair (Quad.move U' v')) (f i))
        (fun i hi => ⟨(hterm i hi).isConn, (hterm i hi).formReads⟩) Y =
      layerPot O (Quad.move U₁ v₁) g A T (fun i => pairFn hG (quadPair (Quad.move U₁ v₁)) (f i)) h.layerSetting.conn_reads Y := by
  refine layerPot_transform h.layerSetting hκ _ hd' hvg hskewg hu (fun x M => ?_) hg hEq h16 hrow fun i hi hX H hH h' hh hb =>
    (h.term i hi).pairFn_gauge (hterm i hi) (hP i hi) (hP' i hi) h.V_mem huG (hinv i hi) (hcfg i hi hX) (hsec i hi hX) hH hh hb
  rw [SmallPlaquettes.norm_Ad_unitary G (huG x)]; linarith only [norm_nonneg M]

end Potentials

end CoreLean.WilsonLoop

end

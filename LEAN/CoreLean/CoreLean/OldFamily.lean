/-
The families of terms which Sections 10 and 11 of BALABAN_CORE.tex read as old terms (`def:regular-terms`, `def:derived-terms`,
`prop:pairs-machinery`).

The proofs of these sections evaluate a term of a family at the following pairs only: at the moved pairs `eq:moved-pair` over an argument (the background
or a representative of the new space) and over the trivial pair, at transforms of such pairs by gauge transformations with values in `G`, and at the minimal
configurations of the torus. So a family is given with

* the class of the pairs on which its terms are regular (`TermDomain.set`), a part of the space `𝔘^c_j(X; α₀, α₁)`,
* the arguments whose moves stay in the class (`TermDomain.arg`): with the gauge field `U` of the argument, a field `𝐀` and a function `ψ'` whose five numbers
  `eq:shift-domain` are at most `min{α₀, α₁}`, the moved pair is in the class if it is in the space.

* `RegularTerms.toOldFamily`: for a family of regular terms the class is the whole space, and every pair is an argument.
* `OldFamily.analyticAt_comp`: a term is analytic along the holomorphic families of the pairs of its class.
* `OldFamily.gauge_inv_line`: the invariance at a complex pair which lies on a holomorphic line of pairs of the class, real at the real parameters. The
  definition asks it at the pairs with values in `G` and `𝔤`.
-/
module

public import CoreLean.SS5
public import CoreLean.DT2
public import CoreLean.HoloOsgood5

@[expose] public section

open Set Matrix Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

/-- The translation `r_*U` of a gauge field on the bonds of `X` by a fine vector `t`. -/
def translateReal (S : SeqDom) (t : Site (SequenceAverages.N0 S)) {X : Set (Tor (ellT S.L S.mT))} (U : SupportedConfig S (fineSet S X) N) :
    SupportedConfig S (fineSet S ((fun z => z + S.ef t) '' X)) N :=
  restrictSupport S _ fun μ y => supportedConfigValue S (fineSet S X) U μ (y - t)

/-- The transport `P_*U` of a gauge field on the bonds of `X` by a signed permutation. -/
def permuteReal (S : SeqDom) (P : SignedPerm) {X : Set (Tor (ellT S.L S.mT))} (U : SupportedConfig S (fineSet S X) N) :
    SupportedConfig S (fineSet S (P.applyT '' X)) N :=
  restrictSupport S _ (P.config 0 (supportedConfigValue S (fineSet S X) U))

/-- **The class of the pairs of a family of terms**, with its arguments. -/
structure TermDomain (Q : PairSetting hG S) (j : ℕ) (α₀ α₁ : ℝ) where
  /-- The pairs on which the terms are regular. -/
  set : ∀ X : Set (Tor (ellT S.L S.mT)), Set (PairOn (N := N) S X)
  /-- The arguments, with their gauge fields. -/
  arg : ∀ X : Set (Tor (ellT S.L S.mT)), Set (PairOn (N := N) S X × SupportedConfig S (fineSet S X) N)
  set_sub : ∀ X, set X ⊆ pairSpace₂ Q j X α₀ α₁
  /-- The pairs of the class with a gauge field over which they are formed. The terms are holomorphic along the families over one gauge field. -/
  over : ∀ X : Set (Tor (ellT S.L S.mT)), Set (PairOn (N := N) S X × SupportedConfig S (fineSet S X) N)
  over_set : ∀ X, ∀ q U, (q, U) ∈ over X → q ∈ set X
  /-- Only the interior values of the second entry matter. -/
  interior_mem : ∀ X, ∀ q ∈ set X, ∀ q' ∈ pairSpace₂ Q j X α₀ α₁, q'.1 = q.1 →
    (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) → q' ∈ set X
  /-- The transforms of a pair of the class by the gauge transformations with values in `G`. -/
  gauge_mem : ∀ X, ∀ q ∈ set X, ∀ w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
    gaugePair S w q ∈ pairSpace₂ Q j X α₀ α₁ → gaugePair S w q ∈ set X
  /-- The last two conditions for the pairs with their gauge fields. -/
  over_interior : ∀ X, ∀ q U, (q, U) ∈ over X → ∀ q' ∈ pairSpace₂ Q j X α₀ α₁, q'.1 = q.1 →
    (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) → (q', U) ∈ over X
  over_gauge : ∀ X, ∀ q U, (q, U) ∈ over X → ∀ w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
    gaugePair S w q ∈ pairSpace₂ Q j X α₀ α₁ → (gaugePair S w q, restrictSupport S (fineSet S X) ((supportedConfigValue S (fineSet S X) U).gauge w)) ∈ over X
  /-- The trivial pair is an argument. -/
  trivial_arg : ∀ X, (restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ))),
    restrictSupport S (fineSet S X) (fun _ _ => 1)) ∈ arg X
  /-- Only the interior values of the second entry of an argument matter. -/
  arg_interior : ∀ X, ∀ q U, (q, U) ∈ arg X → ∀ q' : PairOn (N := N) S X, q'.1 = q.1 →
    (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) → (q', U) ∈ arg X
  /-- The moves over an argument, if the moved pair is a representative over the same gauge field. -/
  move_mem : ∀ X, IsLocDomain S j X → ∀ q U, (q, U) ∈ arg X → ∀ A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ,
    PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A' →
    ∀ (A : Form1 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) → (∀ x, ψ x ∈ G.lieC) →
      FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (min α₀ α₁) A →
      sp S.L S.k j ^ 2 * sup0On S X ψ ≤ min α₀ α₁ →
      sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ ≤ min α₀ α₁ →
      ∀ A'' : XBonds S X → Matrix (Fin N) (Fin N) ℂ, PairSpaceRep Q j X α₀ α₁ α₀ (movedPair S hG q A ψ) U A'' → (movedPair S hG q A ψ, U) ∈ over X

/-- **An argument of a class with half the radii**: `U` and `A'` make `q` a representative of `𝔘^c_j(X; ½α₀, ½α₁)`, and `(q, U)` is an argument. -/
structure TermDomain.ArgRep {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ : ℝ} (𝔡 : TermDomain Q j α₀ α₁) (X : Set (Tor (ellT S.L S.mT)))
    (q : PairOn (N := N) S X) (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ) : Prop where
  rep : PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A'
  arg : (q, U) ∈ 𝔡.arg X

/-- The whole space, with all arguments. -/
def TermDomain.full (Q : PairSetting hG S) (j : ℕ) (α₀ α₁ : ℝ) : TermDomain Q j α₀ α₁ where
  set X := pairSpace₂ Q j X α₀ α₁
  arg _ := univ
  set_sub _ := subset_rfl
  interior_mem _ _ _ _ hq' _ _ := hq'
  gauge_mem _ _ _ _ _ h := h
  over X := {p | p.1 ∈ pairSpace₂ Q j X α₀ α₁}
  over_set _ _ _ h := h
  over_interior _ _ _ _ _ hq' _ _ := hq'
  over_gauge _ _ _ _ _ _ h := h
  trivial_arg _ := mem_univ _
  arg_interior _ _ _ _ _ _ _ := mem_univ _
  move_mem _ _ _ U _ _ _ _ _ _ _ _ _ _ A'' h := ⟨U, A'', h⟩

/-- **A family of old terms at scale `j`** with the constants `α₀`, `α₁`, `E₀`, `κ`: the properties of `def:regular-terms` on the pairs of a class. -/
structure OldFamily (Q : PairSetting hG S) (j : ℕ) (α₀ α₁ E₀ κ : ℝ) where
  /-- The class of the pairs. -/
  dom : TermDomain Q j α₀ α₁
  /-- The terms `𝐄(X, ·, z)`. -/
  E : TermFamily (N := N) S
  /-- (i) Holomorphy along the families of pairs of the class which are formed over one gauge field. -/
  holo : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ {m : ℕ} (c : Fin m → ℂ) (r : Fin m → ℝ) (f : (Fin m → ℂ) → PairOn (N := N) S X),
    DifferentiableOn ℂ (fun w => pairCoords S (f w)) (polydisc c r) → ∀ U : SupportedConfig S (fineSet S X) N,
      (∀ w ∈ polydisc c r, (f w, U) ∈ dom.over X ∧ f w ∈ PairManifold S G X) →
      DifferentiableOn ℂ (fun w => E X (f w) z) (polydisc c r)
  /-- (ii) Gauge invariance, at the real pairs. -/
  gauge_inv : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ dom.set X, (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) →
    ∀ w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) → E X (gaugePair S w q) z = E X q z
  /-- (iii) The bound. -/
  bound : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ dom.set X, ‖E X q z‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)
  /-- (iv) Covariance of the sum. -/
  sum_covariant : ∀ hj : j ≤ S.k, ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry S j)
    (B : LBond (fullSeq S j hj) → Matrix (Fin N) (Fin N) ℂ), (∀ c, B c ∈ G.lie) → (∀ c, ‖B c‖ ≤ ε) →
    ∀ U : Config N (SequenceAverages.N0 S), MinimalField (fullSeq S j hj) hG Q.P.aV0 (fun c => expU (Complex.I • B c)) U →
      (∀ X, IsLocDomain S j X → currentPair S hG X U ∈ dom.set X) →
      (∀ X, IsLocDomain S j X → currentPair S hG X (isometryConfig S r U) ∈ dom.set X) →
      ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E (isometryConfig S r U) z =
        ∑ᶠ (z : Tor (ellT S.L S.mT)) (_ : z ∈ S.TL j), regularSumAt hG j E U z
  /-- (v) Covariance of the terms under the translations by vectors of `Ma_j ℤ⁴`, at a pair of the class whose translate, with the translate of its
  gauge field, is a pair of the class. -/
  grid_covariant : ∀ t : Site (SequenceAverages.N0 S), Blocks.InLat S.L (S.mM + j) t →
    ∀ X, IsLocDomain S j X → SmallLift S X → ∀ z ∈ S.TL j ∩ X, ∀ q U, (q, U) ∈ dom.over X → (translatePair S t q, translateReal S t U) ∈ dom.over _ →
      E _ (translatePair S t q) (z + S.ef t) = E X q z
  /-- (vi) Covariance of the terms under the permutations of the coordinates, at the real pairs. -/
  perm_covariant : ∀ P : SignedPerm, (∀ μ, P.neg μ = false) → ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X,
    ∀ q U, (q, U) ∈ dom.over X → (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) → (permutePair S P q, permuteReal S P U) ∈ dom.over _ →
      E _ (permutePair S P q) (P.applyT z) = E X q z
  /-- (vii) The terms do not depend on the second entry at the bonds of `X` which are not interior. -/
  interior_local : ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ dom.set X, ∀ q' ∈ dom.set X, q.1 = q'.1 →
    (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q.2 b = q'.2 b) → E X q z = E X q' z

variable {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}

omit [NeZero N] in
/-- The polydiscs are open. -/
theorem isOpen_polydisc {m : ℕ} (c : Fin m → ℂ) (r : Fin m → ℝ) : IsOpen (polydisc c r) := by
  have h : polydisc c r = ⋂ i, {z : Fin m → ℂ | ‖z i - c i‖ < r i} := by ext z; simp [polydisc]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- **A family of regular terms is a family of old terms** on the whole space. -/
def RegularTerms.toOldFamily (T : RegularTerms Q j α₀ α₁ E₀ κ) : OldFamily Q j α₀ α₁ E₀ κ where
  dom := .full Q j α₀ α₁
  E := T.E
  holo X hX z hz m c r f hf _ hmem w hw := by
    have hn := (isOpen_polydisc c r).mem_nhds hw
    have hg := hf.differentiableAt hn
    obtain ⟨O, -, hOmem, hF⟩ := T.holo X hX z hz
    obtain ⟨F, hFan, hev⟩ := hF _ (hmem w hw).2 (hOmem _ (hmem w hw).1)
    have hEv : (fun w' => T.E X (f w') z) =ᶠ[𝓝 w] F ∘ fun w' => pairCoords S (f w') := by
      filter_upwards [hg.continuousAt.tendsto.eventually hev, hn] with w' h1 h2
      exact h1 (f w') (hmem w' h2).2 rfl
    exact ((hFan.differentiableAt.comp w hg).congr_of_eventuallyEq hEv).differentiableWithinAt
  gauge_inv X hX z hz q hq _ _ w hw := T.gauge_inv X hX z hz q hq w hw
  bound := T.bound
  sum_covariant := T.sum_covariant
  grid_covariant t ht X hX hsm z hz q _ hq htq := T.grid_covariant t ht X hX hsm z hz q hq htq
  perm_covariant P hP X hX z hz q _ hq h1 h2 hPq := T.perm_covariant P hP X hX z hz q hq h1 h2 hPq
  interior_local := T.interior_local

namespace OldFamily

/-- The gauge invariance at every pair of the class. A family of regular terms has it (`RegularTerms.isInvariant`); for a family on the pairs of the
constructions it is known at the real pairs and along the families which are real at real parameters. -/
def IsInvariant (T : OldFamily Q j α₀ α₁ E₀ κ) : Prop :=
  ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ T.dom.set X,
    ∀ w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) → T.E X (gaugePair S w q) z = T.E X q z

theorem _root_.CoreLean.RetainedSmallField.RegularTerms.isInvariant (T : RegularTerms Q j α₀ α₁ E₀ κ) : T.toOldFamily.IsInvariant := T.gauge_inv

/-- **A term is analytic along the holomorphic families of the pairs of its class** over one gauge field, with parameters in a space of finite
dimension. -/
theorem analyticAt_comp (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X) {z : Tor (ellT S.L S.mT)}
    (hz : z ∈ S.TL j ∩ X) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {f : V → PairOn (N := N) S X} {v₀ : V}
    (hf : ∀ᶠ v in 𝓝 v₀, DifferentiableAt ℂ (fun v => pairCoords S (f v)) v) {U : SupportedConfig S (fineSet S X) N}
    (hD : ∀ᶠ v in 𝓝 v₀, (f v, U) ∈ T.dom.over X ∧ f v ∈ PairManifold S G X) :
    AnalyticAt ℂ (fun v => T.E X (f v) z) v₀ := by
  let L : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFunL
  have hL : Filter.Tendsto L.symm (𝓝 (L v₀)) (𝓝 v₀) := by
    have h1 := L.symm.continuous.tendsto (L v₀)
    rwa [L.symm_apply_apply] at h1
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hL.eventually (hf.and hD))
  have hsub : ∀ w ∈ polydisc (L v₀) (fun _ => r), w ∈ ball (L v₀) r := fun w hw => by
    rw [mem_ball, dist_eq_norm]
    exact (pi_norm_lt_iff hr).2 hw
  have h2 := HoloOsgood.analyticOnNhd_of_differentiableOn_pi (isOpen_polydisc (L v₀) fun _ => r) (T.holo X hX z hz (L v₀) (fun _ => r) (fun w => f (L.symm w))
    (fun w hw => ((hball w (hsub w hw)).1.comp w L.symm.differentiableAt).differentiableWithinAt) U fun w hw => (hball w (hsub w hw)).2) (L v₀)
      fun i => by rw [sub_self, norm_zero]; exact hr
  have h4 : AnalyticAt ℂ ((fun w => T.E X (f (L.symm w)) z) ∘ L) v₀ := AnalyticAt.comp h2 (L.analyticAt v₀)
  refine h4.congr (Filter.Eventually.of_forall fun v => ?_)
  show T.E X (f (L.symm (L v))) z = T.E X (f v) z
  rw [L.symm_apply_apply]

/-- **The invariance at complex pairs**: along a holomorphic family of pairs of the class over a connected open set of the complex plane, real at the real
parameters, whose transform is in the class. -/
theorem gauge_inv_line (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X) {z : Tor (ellT S.L S.mT)}
    (hz : z ∈ S.TL j ∩ X) {O : Set ℂ} (hO : IsOpen O) (hOc : IsPreconnected O) {f : ℂ → PairOn (N := N) S X}
    (hf : DifferentiableOn ℂ (fun w => pairCoords S (f w)) O) {U U' : SupportedConfig S (fineSet S X) N}
    (hmem : ∀ w ∈ O, (f w, U) ∈ T.dom.over X ∧ f w ∈ PairManifold S G X)
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    (hf' : DifferentiableOn ℂ (fun w => pairCoords S (gaugePair S u (f w))) O)
    (hmem' : ∀ w ∈ O, (gaugePair S u (f w), U') ∈ T.dom.over X ∧ gaugePair S u (f w) ∈ PairManifold S G X) (h0 : (0 : ℂ) ∈ O)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ O → (∀ b, (f t).1 b ∈ G.carrier) ∧ ∀ b, (f t).2 b ∈ G.lie) {w : ℂ} (hw : w ∈ O) :
    T.E X (gaugePair S u (f w)) z = T.E X (f w) z := by
  have h1 : AnalyticOnNhd ℂ (fun w => T.E X (gaugePair S u (f w)) z) O := fun w hw => T.analyticAt_comp hX hz
    ((hO.eventually_mem hw).mono fun v hv => hf'.differentiableAt (hO.mem_nhds hv)) ((hO.eventually_mem hw).mono hmem')
  have h2 : AnalyticOnNhd ℂ (fun w => T.E X (f w) z) O := fun w hw => T.analyticAt_comp hX hz
    ((hO.eventually_mem hw).mono fun v hv => hf.differentiableAt (hO.mem_nhds hv)) ((hO.eventually_mem hw).mono hmem)
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 hOc h0 ?_ hw
  have h3 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht h => ht (Complex.ofReal_eq_zero.1 h))
    have := Complex.continuous_ofReal.tendsto (0 : ℝ)
    rw [Complex.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4 : ∀ᶠ t : ℝ in 𝓝[≠] 0, (t : ℂ) ∈ O :=
    (Complex.continuous_ofReal.continuousAt.eventually_mem (hO.mem_nhds (by rwa [Complex.ofReal_zero]))).filter_mono nhdsWithin_le_nhds
  exact h3.frequently (h4.mono fun t ht =>
    T.gauge_inv X hX z hz _ (T.dom.over_set _ _ _ (hmem _ ht).1) (hreal t ht).1 (hreal t ht).2 u hu).frequently

end OldFamily

end RetainedSmallField
end CoreLean

end

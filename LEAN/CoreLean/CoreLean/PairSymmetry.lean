module

public import CoreLean.LAStepGridRep

@[expose] public section

/-! # The classes of pairs under the translations and the permutations of the torus

BALABAN_CORE.tex, `def:regular-terms`(v), (vi), `def:derived-terms`(v), (vi), and the steps on these properties in the proofs of
`thm:small-field-step`(i) and `thm:collected-step`. A translation by a vector of a coarse lattice and a permutation of the coordinates map the sites, the
bonds, and the plaquettes of the torus onto themselves; the moved pairs, their bounds, and the gauge transformations are transported with the pairs. A class
of pairs need not be carried to itself: the pairs of the constructions at a scale may be formed over pairs of higher scales, whose cubes the translation does
not preserve. The two properties therefore suppose that the transport of the pair, with its gauge field, belongs to the class; and a step reads the terms at
the pairs of the restricted class of those pairs whose transports belong to the class.

* `LatSym`: a symmetry of the lattice; `LatSym.pair`, `LatSym.real`, `LatSym.form`: the transports.
* `LatSym.pair_moved`: **the transport of a moved pair is the moved transport**; `LatSym.fieldBounds`, `LatSym.holder0`: the bounds of the fields of a move.
* `TermDomain.pull`: **the pairs of a class whose transports belong to the class**. -/

open Set Matrix Topology Metric
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

/-- The image of a domain under an isometry of the torus which preserves the lattice of the centres and permutes the directions of the walls is a domain. -/
theorem isLocDomain_image {E : Tor (ellT S.L S.mT) → Tor (ellT S.L S.mT)} (σ : Equiv.Perm (Fin 4)) {s : ℝ} (hd : ∀ z w, dist (E z) (E w) = dist z w)
    (hs : Function.Surjective E) (hl : ∀ c ∈ Lat (ellT S.L S.mT) s, E c ∈ Lat (ellT S.L S.mT) s)
    (hw : ∀ c μ, E (c + wallVec S s μ) = E c + wallVec S s (σ μ)) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomainSide S s X) :
    IsLocDomainSide S s (E '' X) := by
  obtain ⟨C, hC, rfl, hcon⟩ := hX
  refine ⟨E '' C, ?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact hl c (hC hc)
  · ext y
    obtain ⟨y, rfl⟩ := hs y
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
      exact e ▸ mem_iUnion₂.2 ⟨_, ⟨c, hc, rfl⟩, Metric.mem_closedBall.2 ((hd z c).le.trans (Metric.mem_closedBall.1 hzc))⟩
    · intro hy
      obtain ⟨_, ⟨c, hc, rfl⟩, hyc⟩ := mem_iUnion₂.1 hy
      exact ⟨y, mem_iUnion₂.2 ⟨c, hc, Metric.mem_closedBall.2 ((hd y c).symm.le.trans (Metric.mem_closedBall.1 hyc))⟩, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    refine Relation.ReflTransGen.lift E (fun a b h => ?_) _ _ (hcon c hc c' hc')
    obtain ⟨h1, h2, μ, h3⟩ := h
    exact ⟨⟨a, h1, rfl⟩, ⟨b, h2, rfl⟩, σ μ, h3.imp (fun h => by rw [h, hw]) fun h => by rw [h, hw]⟩

/-- **A symmetry of the lattice** which maps positive bonds to positive bonds: a bijection `e` of the sites with a permutation `σ` of the directions, and the
map `E` of the torus. -/
structure LatSym (S : SeqDom) where
  σ : Equiv.Perm (Fin 4)
  e : Site (SequenceAverages.N0 S) ≃ Site (SequenceAverages.N0 S)
  E : Tor (ellT S.L S.mT) → Tor (ellT S.L S.mT)
  E_inj : Function.Injective E
  ef : ∀ x, S.ef (e x) = E (S.ef x)
  e_ofs : ∀ x w, e (ofs x w) = ofs (e x) (w ∘ σ.symm)

namespace LatSym

variable (g : LatSym S) {X : Set (Tor (ellT S.L S.mT))}

lemma e_unit (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) : g.e (x + unit _ μ) = g.e x + unit _ (g.σ μ) := by
  have h : (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) ∘ g.σ.symm = Pi.single (g.σ μ) 1 := funext fun ν => by
    show (Pi.single μ (1 : ℤ) : Fin 4 → ℤ) (g.σ.symm ν) = _
    by_cases hν : ν = g.σ μ
    · subst hν; rw [Equiv.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne fun h => hν (by rw [← h, Equiv.apply_symm_apply])]
  rw [add_unit_eq_ofs, g.e_ofs, h, ← add_unit_eq_ofs]

lemma e_sub_unit (x : Site (SequenceAverages.N0 S)) (μ : Fin 4) : g.e (x - unit _ μ) = g.e x - unit _ (g.σ μ) :=
  eq_sub_of_add_eq (by rw [← g.e_unit, sub_add_cancel])

lemma mem_fine {x : Site (SequenceAverages.N0 S)} : g.e x ∈ fineSet S (g.E '' X) ↔ x ∈ fineSet S X := by
  show S.ef (g.e x) ∈ g.E '' X ↔ S.ef x ∈ X
  rw [g.ef]
  exact g.E_inj.mem_set_image

lemma mem_bond {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} :
    (g.σ μ, g.e x) ∈ supportBondSet S (fineSet S (g.E '' X)) ↔ (μ, x) ∈ supportBondSet S (fineSet S X) := by
  show g.e x ∈ fineSet S _ ∧ g.e x + unit _ (g.σ μ) ∈ fineSet S _ ↔ x ∈ fineSet S X ∧ x + unit _ μ ∈ fineSet S X
  rw [← g.e_unit, g.mem_fine, g.mem_fine]

lemma mem_plaq {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} :
    PlaqIn (fineSet S (g.E '' X)) (g.σ μ) (g.σ ν) (g.e x) ↔ PlaqIn (fineSet S X) μ ν x := by
  unfold PlaqIn
  rw [← g.e_unit, ← g.e_unit, ← g.e_unit, g.mem_fine, g.mem_fine, g.mem_fine, g.mem_fine]

lemma mem_interior {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (h : IsInteriorBond S (fineSet S X) μ x) :
    IsInteriorBond S (fineSet S (g.E '' X)) (g.σ μ) (g.e x) :=
  ⟨g.mem_bond.2 h.1, fun ν hν => by
    obtain ⟨ν, rfl⟩ := g.σ.surjective ν
    rw [← g.e_sub_unit, g.mem_plaq, g.mem_plaq]
    exact h.2 ν fun e => hν (by rw [e])⟩

lemma interior_of {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (h : IsInteriorBond S (fineSet S (g.E '' X)) (g.σ μ) (g.e x)) :
    IsInteriorBond S (fineSet S X) μ x :=
  ⟨g.mem_bond.1 h.1, fun ν hν => by
    have h2 := h.2 (g.σ ν) fun e => hν (g.σ.injective e)
    rw [← g.e_sub_unit, g.mem_plaq, g.mem_plaq] at h2
    exact h2⟩

/-- Every bond of the image is the image of a bond. -/
lemma bond_cases {P : XBonds S (g.E '' X) → Prop}
    (h : ∀ μ x (hx : (μ, x) ∈ supportBondSet S (fineSet S X)), P ⟨(g.σ μ, g.e x), g.mem_bond.2 hx⟩) (b) : P b := by
  obtain ⟨⟨μ, y⟩, hb⟩ := b
  obtain ⟨μ, rfl⟩ := g.σ.surjective μ
  obtain ⟨x, rfl⟩ := g.e.surjective y
  exact h μ x (g.mem_bond.1 hb)

/-! ### The transports -/

/-- The transport of a configuration. -/
def cfg {α : Type*} (U : Fin 4 → Site (SequenceAverages.N0 S) → α) : Fin 4 → Site (SequenceAverages.N0 S) → α :=
  fun ν y => U (g.σ.symm ν) (g.e.symm y)

@[simp] lemma cfg_apply {α : Type*} (U : Fin 4 → Site (SequenceAverages.N0 S) → α) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    g.cfg U (g.σ μ) (g.e x) = U μ x := by
  unfold cfg; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The transport of a pair. -/
def pair (q : PairOn (N := N) S X) : PairOn (N := N) S (g.E '' X) :=
  restrictPair S _ (g.cfg (pairConfig S q)) (g.cfg (formValue S X q.2))

/-- The transport of a gauge field. -/
def real (U : SupportedConfig S (fineSet S X) N) : SupportedConfig S (fineSet S (g.E '' X)) N :=
  restrictSupport S _ (g.cfg (supportedConfigValue S (fineSet S X) U))

omit [NeZero N] in
lemma value_restrict (U : Config N (SequenceAverages.N0 S)) {W : Set (Site (SequenceAverages.N0 S))} {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : (μ, x) ∈ supportBondSet S W) : supportedConfigValue S W (restrictSupport S W U) μ x = U μ x :=
  configValue_on S _ hx

omit [NeZero N] in
lemma value_real (U : SupportedConfig S (fineSet S X) N) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    supportedConfigValue S (fineSet S (g.E '' X)) (g.real U) (g.σ μ) (g.e x) = supportedConfigValue S (fineSet S X) U μ x := by
  by_cases h : (μ, x) ∈ supportBondSet S (fineSet S X)
  · exact (value_restrict _ (g.mem_bond.2 h)).trans (g.cfg_apply _ μ x)
  · unfold supportedConfigValue; rw [dite_eq_right h, dite_eq_right (mt g.mem_bond.1 h)]

omit [NeZero N] in
lemma value_pair (q : PairOn (N := N) S X) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    pairConfig S (g.pair q) (g.σ μ) (g.e x) = pairConfig S q μ x := g.value_real q.1 μ x

omit [NeZero N] in
lemma value_second (q : PairOn (N := N) S X) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    formValue S (g.E '' X) (g.pair q).2 (g.σ μ) (g.e x) = formValue S X q.2 μ x := by
  by_cases h : (μ, x) ∈ supportBondSet S (fineSet S X)
  · exact (formValue_on S _ (g.mem_bond.2 h)).trans (g.cfg_apply (formValue S X q.2) μ x)
  · unfold formValue; rw [dite_eq_right h, dite_eq_right (mt g.mem_bond.1 h)]

omit [NeZero N] in
lemma pair_fst (q : PairOn (N := N) S X) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (h : (μ, x) ∈ supportBondSet S (fineSet S X)) :
    (g.pair q).1 ⟨(g.σ μ, g.e x), g.mem_bond.2 h⟩ = q.1 ⟨(μ, x), h⟩ :=
  (g.cfg_apply _ μ x).trans (configValue_on S _ h)

omit [NeZero N] in
lemma pair_snd (q : PairOn (N := N) S X) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (h : (μ, x) ∈ supportBondSet S (fineSet S X)) :
    (g.pair q).2 ⟨(g.σ μ, g.e x), g.mem_bond.2 h⟩ = q.2 ⟨(μ, x), h⟩ :=
  (g.cfg_apply _ μ x).trans (formValue_on S _ h)

omit [NeZero N] in
/-- The transport of a gauge transform. -/
lemma pair_gauge (q : PairOn (N := N) S X) (w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    g.pair (gaugePair S w q) = gaugePair S (fun y => w (g.e.symm y)) (g.pair q) := by
  refine Prod.ext (funext (g.bond_cases fun μ x h => ?_)) (funext (g.bond_cases fun μ x h => ?_))
  · rw [g.pair_fst _ h]
    show w x * pairConfig S q μ x * (w (x + unit _ μ))⁻¹ =
      w (g.e.symm (g.e x)) * pairConfig S (g.pair q) (g.σ μ) (g.e x) * (w (g.e.symm (g.e x + unit _ (g.σ μ))))⁻¹
    rw [g.value_pair, ← g.e_unit, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rw [g.pair_snd _ h]
    show Ad (w x) (formValue S X q.2 μ x) = Ad (w (g.e.symm (g.e x))) (formValue S (g.E '' X) (g.pair q).2 (g.σ μ) (g.e x))
    rw [g.value_second, Equiv.symm_apply_apply]

omit [NeZero N] in
lemma real_gauge (U : SupportedConfig S (fineSet S X) N) (w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    g.real (restrictSupport S (fineSet S X) ((supportedConfigValue S (fineSet S X) U).gauge w)) =
      restrictSupport S (fineSet S (g.E '' X)) ((supportedConfigValue S (fineSet S (g.E '' X)) (g.real U)).gauge fun y => w (g.e.symm y)) := by
  refine funext (g.bond_cases fun μ x h => ?_)
  refine (g.cfg_apply _ μ x).trans ((value_restrict _ h).trans ?_)
  show w x * supportedConfigValue S (fineSet S X) U μ x * (w (x + unit _ μ))⁻¹ =
    w (g.e.symm (g.e x)) * supportedConfigValue S (fineSet S (g.E '' X)) (g.real U) (g.σ μ) (g.e x) * (w (g.e.symm (g.e x + unit _ (g.σ μ))))⁻¹
  rw [g.value_real, ← g.e_unit, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The trivial pair is transported to the trivial pair. -/
lemma pair_trivial (hG : G.LieInput) : g.pair (restrictPair S X (fun _ _ => 1) (current (aC S) hG (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)))) =
    restrictPair S (g.E '' X) (fun _ _ => 1) (current (aC S) hG (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ))) := by
  have h0 : current (aC S) hG (fun _ _ => 1 : Config N (SequenceAverages.N0 S)) = 0 := current_oneC _ hG
  rw [h0]
  refine Prod.ext (funext (g.bond_cases fun μ x h => ?_)) (funext (g.bond_cases fun μ x h => ?_))
  · exact g.pair_fst _ h
  · exact g.pair_snd _ h

omit [NeZero N] in
lemma real_trivial : g.real (restrictSupport S (fineSet S X) (fun _ _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ))) =
    restrictSupport S (fineSet S (g.E '' X)) fun _ _ => 1 :=
  funext (g.bond_cases fun μ x h => (g.cfg_apply _ μ x).trans (value_restrict _ h))

/-! ### The moves -/

omit [NeZero N] in
lemma agree {U U' : Config N (SequenceAverages.N0 S)} (h : ∀ μ x, U' (g.σ μ) (g.e x) = U μ x) (x : Site (SequenceAverages.N0 S)) (R : ℕ) :
    AgreeP g.σ U U' x (g.e x) R := fun w _ μ => by rw [← g.e_ofs, h]

omit [NeZero N] in
lemma fagree (A : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) (R : ℕ) : FAgreeP g.σ A (g.cfg A) x (g.e x) R :=
  fun w _ μ => by rw [← g.e_ofs, g.cfg_apply]

/-- **The transport of a moved pair is the moved transport**, for the transports of the form and of the function. -/
theorem pair_moved (hG : G.LieInput) (q : PairOn (N := N) S X) (A : Form1 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) :
    g.pair (movedPair S hG q A ψ) = movedPair S hG (g.pair q) (g.cfg A) (fun y => ψ (g.e.symm y)) := by
  have hE : ∀ μ x, expMul (aC S) (g.cfg A) (pairConfig S (g.pair q)) (g.σ μ) (g.e x) = expMul (aC S) A (pairConfig S q) μ x := fun μ x => by
    show expU ((Complex.I * aC S) • g.cfg A (g.σ μ) (g.e x)) * pairConfig S (g.pair q) (g.σ μ) (g.e x) =
      expU ((Complex.I * aC S) • A μ x) * pairConfig S q μ x
    rw [g.cfg_apply, g.value_pair]
  -- the second entry of a moved pair is affine in the function
  have hψ : ∀ (U : Config N (SequenceAverages.N0 S)) (J B : Form1 N (SequenceAverages.N0 S)) (φ : Form0 N (SequenceAverages.N0 S)) μ x,
      movedSecond S hG U J B φ μ x = movedSecond S hG U J B 0 μ x + D0 (aC S) U φ μ x := fun U J B φ μ x => by
    have h0 : D0 (aC S) U (0 : Form0 N (SequenceAverages.N0 S)) μ x = 0 := by
      simp only [D0, Dfw, Pi.zero_apply, Ad, mul_zero, zero_mul, sub_zero, smul_zero]
    unfold movedSecond
    rw [h0]; abel
  refine Prod.ext (funext (g.bond_cases fun μ x h => ?_)) (funext (g.bond_cases fun μ x h => ?_))
  · rw [g.pair_fst _ h]
    show MovedPlaquette.move (pairConfig S q) A (SequenceAverages.a0 S) μ x =
      MovedPlaquette.move (pairConfig S (g.pair q)) (g.cfg A) (SequenceAverages.a0 S) (g.σ μ) (g.e x)
    rw [DirectAction.move_eq_expMul, DirectAction.move_eq_expMul]
    exact (hE μ x).symm
  · rw [g.pair_snd _ h]
    show movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ μ x =
      movedSecond S hG (pairConfig S (g.pair q)) (formValue S (g.E '' X) (g.pair q).2) (g.cfg A) (fun y => ψ (g.e.symm y)) (g.σ μ) (g.e x)
    rw [hψ, hψ (pairConfig S (g.pair q)), movedSecond_agree hG rfl (g.agree (g.value_pair q) x 4) (g.fagree A x 4) (g.agree hE x 4) μ (g.value_second q μ x)]
    congr 1
    show (aC S)⁻¹ • (Ad (pairConfig S q μ x) (ψ (x + unit _ μ)) - ψ x) =
      (aC S)⁻¹ • (Ad (pairConfig S (g.pair q) (g.σ μ) (g.e x)) (ψ (g.e.symm (g.e x + unit _ (g.σ μ)))) - ψ (g.e.symm (g.e x)))
    rw [g.value_pair, ← g.e_unit, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-! ### The bounds of the fields -/

section Bounds

variable {n : ℕ} {X₀ : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S n X₀) (hσ : τ.σ = g.σ) (hτ : ∀ x, τ.map x = g.e x)
  (hX₀ : fineSet S X ⊆ X₀) {i j : ℕ} (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) i) X)
  (hX' : IsCubeUnion S (gridSide S (S.L ^ S.mM) i) (g.E '' X)) (hN : 7 ≤ SequenceAverages.N0 S)
  (hNj : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S)
  {U U' : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U' (g.σ μ) (g.e x) = U μ x)

include hτ in
lemma image_fine : τ.map '' fineSet S X = fineSet S (g.E '' X) := by
  ext y
  obtain ⟨x, rfl⟩ := g.e.surjective y
  rw [g.mem_fine]
  exact ⟨fun ⟨x', h, e⟩ => g.e.injective ((hτ x').symm.trans e) ▸ h, fun h => ⟨x, h, hτ x⟩⟩

include hσ hτ hX₀ hX hX' hN hNj hU in
theorem holder0 (β : ℝ) (ψ : Form0 N (SequenceAverages.N0 S)) :
    holder0On S (g.E '' X) j U' β (fun y => ψ (g.e.symm y)) = holder0On S X j U β ψ := by
  have hWW := g.image_fine τ hτ (X := X)
  obtain ⟨C, hC, hCe⟩ := RetainedUnit.cubes_odd hX rfl
  obtain ⟨C', hC', hCe'⟩ := RetainedUnit.cubes_odd hX' rfl
  have ht : ∀ {Y : Set (Tor (ellT S.L S.mT))},
      (fun (_ : Unit) (x x' : Site (SequenceAverages.N0 S)) => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ Y) =
      fun _ x x' => True ∧ pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ Y := fun {Y} => by funext _ x x'; simp
  unfold holder0On
  rw [ht, ht]
  rw [hCe] at hX₀ hWW ⊢
  rw [← hCe, hCe'] at hWW ⊢
  rw [hCe] at hWW ⊢
  exact holderOn_map τ (le_trans (by norm_num) hN) (le_trans (by norm_num) hN) rfl hC hC' hX₀ hWW (fun _ : Unit => siteOffsets)
    (fun _ => siteOffsets_nonempty) (fun _ => by simp [siteOffsets]) (fun _ o ho κ => by simp [siteOffsets] at ho; subst ho; simp) (fun _ => True)
    (Equiv.refl Unit) (fun _ => Iff.rfl) (fun _ ν => by simp [siteOffsets]) j hNj hNj (fun μ y _ _ => by rw [hσ, hτ]; exact hU μ y) β _ _
    fun _ y _ => by rw [hτ, Equiv.symm_apply_apply]

include hτ in
theorem sup0 (ψ : Form0 N (SequenceAverages.N0 S)) : sup0On S (g.E '' X) (fun y => ψ (g.e.symm y)) = sup0On S X ψ :=
  sup0On_map τ (g.image_fine τ hτ) fun y _ => by rw [hτ, Equiv.symm_apply_apply]

include hσ hτ hX₀ hX hN hNj hU in
/-- **The transport of a field has the bounds of the field on the image `Y` of the set, and conversely.** -/
theorem fieldBounds_iff {Y : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) i) Y) (hWW : τ.map '' fineSet S X = fineSet S Y)
    {β h : ℝ} {A : Form1 N (SequenceAverages.N0 S)} : FieldBounds S Y j U' β h (g.cfg A) ↔ FieldBounds S X j U β h A := by
  have hA : ∀ ν y, g.cfg A (τ.σ ν) (τ.map y) = A ν y := fun ν y => by rw [hσ, hτ, g.cfg_apply]
  have hV : ∀ μ y, U' (τ.σ μ) (τ.map y) = U μ y := fun μ y => by rw [hσ, hτ, hU]
  have e1 := sup1On_map τ hN hN hX₀ hWW fun μ y _ => hA μ y
  have e2 := supGradOn_map τ hN hN hX₀ hWW rfl (fun μ y _ => hV μ y) fun ν y _ => hA ν y
  have e3 : holderGradOn S Y j U' β (g.cfg A) = holderGradOn S X j U β A := by
    have hg : ∀ (q : Fin 4 × Fin 4) x, Transports.gradU (aC S) U' (g.cfg A) (Equiv.prodCongr τ.σ τ.σ q) (τ.map x) = Transports.gradU (aC S) U A q x :=
      fun q x => by
        show (aC S)⁻¹ • (Ad (U' (τ.σ q.1) (τ.map x)) (g.cfg A (τ.σ q.2) (τ.map x + CoreLean.unit _ (τ.σ q.1))) - g.cfg A (τ.σ q.2) (τ.map x)) =
          (aC S)⁻¹ • (Ad (U q.1 x) (A q.2 (x + CoreLean.unit _ q.1)) - A q.2 x)
        have e : τ.map x + CoreLean.unit _ (τ.σ q.1) = τ.map (x + CoreLean.unit _ q.1) := by rw [hτ, hτ, hσ]; exact (g.e_unit x q.1).symm
        rw [e, hV, hA, hA]
    obtain ⟨C, hC, hCe⟩ := RetainedUnit.cubes_odd hX rfl
    obtain ⟨C', hC', hCe'⟩ := RetainedUnit.cubes_odd hY rfl
    have ht : ∀ {Y : Set (Tor (ellT S.L S.mT))}, (fun (q : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)) =>
        pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ Y) =
        fun q x x' => True ∧ pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) x x' ⊆ Y := fun {Y} => by funext q x x'; simp
    unfold holderGradOn
    rw [ht, ht]
    rw [hCe'] at hWW ⊢
    rw [hCe] at hX₀ hWW ⊢
    exact holderOn_map τ (le_trans (by norm_num) hN) (le_trans (by norm_num) hN) rfl hC hC' hX₀ hWW
        (fun q : Fin 4 × Fin 4 => squareOffsets q.1 q.2) (fun q => squareOffsets_nonempty q.1 q.2) (fun q => by simp [squareOffsets])
        (fun q => squareOffsets_range q.1 q.2) (fun _ => True) (Equiv.prodCongr τ.σ τ.σ) (fun _ => Iff.rfl)
        (fun q ν => offsets_perm τ.σ (squareOffsets_perm τ.σ q.1 q.2) _ _ ν) j hNj hNj (fun μ y _ _ => hV μ y) β _ _ fun q y _ => hg q y
  exact ⟨fun h => ⟨e1 ▸ h.sup, e2 ▸ h.grad, e3 ▸ h.holder⟩, fun h => ⟨e1.symm ▸ h.sup, e2.symm ▸ h.grad, e3.symm ▸ h.holder⟩⟩

include hσ hτ hX₀ hX hX' hN hNj hU in
/-- **The transport of a field has the bounds of the field.** -/
theorem fieldBounds {β h : ℝ} {A : Form1 N (SequenceAverages.N0 S)} (hF : FieldBounds S X j U β h A) :
    FieldBounds S (g.E '' X) j U' β h (g.cfg A) := (g.fieldBounds_iff τ hσ hτ hX₀ hX hN hNj hU hX' (g.image_fine τ hτ)).2 hF

end Bounds

end LatSym

/-! ### The restricted class -/

/-- **The pairs of a class whose transports belong to the class**, on the domains with a property `D`, on which the representatives and the bounds of the
fields are transported. -/
def TermDomain.pull {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ : ℝ} (𝔡 : TermDomain Q j α₀ α₁) (g : LatSym S) (D : Set (Tor (ellT S.L S.mT)) → Prop)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hloc : ∀ X, D X → IsLocDomain S j (g.E '' X))
    (hrep : ∀ X, D X → ∀ a₀ a₁, 0 < a₀ → 0 < a₁ → a₀ ≤ α₀ → a₁ ≤ α₁ → ∀ (q : PairOn (N := N) S X) (U : SupportedConfig S (fineSet S X) N)
      (A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ), PairSpaceRep Q j X a₀ a₁ a₀ q U A' → ∃ A'', PairSpaceRep Q j (g.E '' X) a₀ a₁ a₀ (g.pair q) (g.real U) A'')
    (hfld : ∀ X, D X → ∀ (U : SupportedConfig S (fineSet S X) N) (h : ℝ) (A : Form1 N (SequenceAverages.N0 S)),
      FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h A →
        FieldBounds S (g.E '' X) j (supportedConfigValue S (fineSet S (g.E '' X)) (g.real U)) Q.βd h (g.cfg A))
    (hfun : ∀ X, D X → ∀ (U : SupportedConfig S (fineSet S X) N) (ψ : Form0 N (SequenceAverages.N0 S)),
      sup0On S (g.E '' X) (fun y => ψ (g.e.symm y)) = sup0On S X ψ ∧
        holder0On S (g.E '' X) j (supportedConfigValue S (fineSet S (g.E '' X)) (g.real U)) Q.βd (fun y => ψ (g.e.symm y)) =
          holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ) : TermDomain Q j α₀ α₁ :=
  have hsp : ∀ X, D X → ∀ q ∈ pairSpace₂ Q j X α₀ α₁, g.pair q ∈ pairSpace₂ Q j (g.E '' X) α₀ α₁ := fun X hX q ⟨U, A', h⟩ =>
    (hrep X hX α₀ α₁ hα₀ hα₁ le_rfl le_rfl q U A' h).elim fun A'' h' => ⟨g.real U, A'', h'⟩
  have hint : ∀ X, ∀ q q' : PairOn (N := N) S X, q'.1 = q.1 →
      (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 → q'.2 b = q.2 b) → (g.pair q').1 = (g.pair q).1 ∧
        ∀ b : XBonds S (g.E '' X), IsInteriorBond S (fineSet S (g.E '' X)) b.val.1 b.val.2 → (g.pair q').2 b = (g.pair q).2 b := fun X q q' h1 h2 =>
    ⟨congrArg g.real h1, g.bond_cases fun μ x h hb => by rw [g.pair_snd _ h, g.pair_snd _ h]; exact h2 _ (g.interior_of hb)⟩
  { set := fun X => {q | q ∈ 𝔡.set X ∧ (D X → ∃ U, (q, U) ∈ 𝔡.over X ∧ (g.pair q, g.real U) ∈ 𝔡.over (g.E '' X))}
    arg := fun X => {p | p ∈ 𝔡.arg X ∧ (D X → (g.pair p.1, g.real p.2) ∈ 𝔡.arg (g.E '' X))}
    over := fun X => {p | p ∈ 𝔡.over X ∧ (D X → (g.pair p.1, g.real p.2) ∈ 𝔡.over (g.E '' X))}
    set_sub := fun X _ hq => 𝔡.set_sub X hq.1
    over_set := fun X q U h => ⟨𝔡.over_set X q U h.1, fun hX => ⟨U, h.1, h.2 hX⟩⟩
    interior_mem := fun X q hq q' hq' h1 h2 => ⟨𝔡.interior_mem X q hq.1 q' hq' h1 h2, fun hX =>
      let ⟨U, h3, h4⟩ := hq.2 hX
      ⟨U, 𝔡.over_interior X q U h3 q' hq' h1 h2, 𝔡.over_interior _ _ _ h4 _ (hsp X hX q' hq') (hint X q q' h1 h2).1 (hint X q q' h1 h2).2⟩⟩
    gauge_mem := fun X q hq w hw h => ⟨𝔡.gauge_mem X q hq.1 w hw h, fun hX => by
      obtain ⟨U, h3, h4⟩ := hq.2 hX
      refine ⟨_, 𝔡.over_gauge X q U h3 w hw h, ?_⟩
      have h5 := hsp X hX _ h
      rw [g.pair_gauge] at h5 ⊢
      rw [g.real_gauge]
      exact 𝔡.over_gauge _ _ _ h4 _ (fun y => hw _) h5⟩
    over_interior := fun X q U h q' hq' h1 h2 => ⟨𝔡.over_interior X q U h.1 q' hq' h1 h2, fun hX =>
      𝔡.over_interior _ _ _ (h.2 hX) _ (hsp X hX q' hq') (hint X q q' h1 h2).1 (hint X q q' h1 h2).2⟩
    over_gauge := fun X q U h w hw hq => ⟨𝔡.over_gauge X q U h.1 w hw hq, fun hX => by
      have h5 := hsp X hX _ hq
      show (g.pair (gaugePair S w q), g.real _) ∈ _
      rw [g.pair_gauge] at h5 ⊢
      rw [g.real_gauge]
      exact 𝔡.over_gauge _ _ _ (h.2 hX) _ (fun y => hw _) h5⟩
    trivial_arg := fun X => ⟨𝔡.trivial_arg X, fun _ => by
      show (g.pair _, g.real _) ∈ _
      rw [g.pair_trivial, g.real_trivial]
      exact 𝔡.trivial_arg _⟩
    arg_interior := fun X q U h q' h1 h2 => ⟨𝔡.arg_interior X q U h.1 q' h1 h2, fun hX =>
      𝔡.arg_interior _ _ _ (h.2 hX) _ (hint X q q' h1 h2).1 (hint X q q' h1 h2).2⟩
    move_mem := fun X hX q U ha A' hR A ψ hA hψ hF hψ1 hψ2 A'' h => ⟨𝔡.move_mem X hX q U ha.1 A' hR A ψ hA hψ hF hψ1 hψ2 A'' h, fun hD => by
      obtain ⟨B, hB⟩ := hrep X hD _ _ (half_pos hα₀) (half_pos hα₁) (half_le_self hα₀.le) (half_le_self hα₁.le) q U A' hR
      obtain ⟨B', hB'⟩ := hrep X hD _ _ hα₀ hα₁ le_rfl le_rfl _ U A'' h
      show (g.pair (movedPair S hG q A ψ), g.real U) ∈ _
      rw [g.pair_moved] at hB' ⊢
      exact 𝔡.move_mem _ (hloc X hD) _ _ (ha.2 hD) B hB _ _ (fun μ y => hA _ _) (fun y => hψ _) (hfld X hD U _ A hF)
        (by rw [(hfun X hD U ψ).1]; exact hψ1) (by rw [(hfun X hD U ψ).2]; exact hψ2) B' hB'⟩ }

end RetainedSmallField
end CoreLean

end

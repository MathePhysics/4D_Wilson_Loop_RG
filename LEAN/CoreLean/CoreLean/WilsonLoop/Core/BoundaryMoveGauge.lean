module

public import CoreLean.WilsonLoop.Core.BoundaryInvariance

@[expose] public section

/-!
# The covariance of the move of a boundary term

The rest of `prop:boundary-potentials-pairs`(ii) (Core, `BALABAN_CORE.tex`): the hypothesis on the terms in
`BoundarySetting.boundaryPot_transform` for the functions `Φ_𝐁` of a move.

* `boundaryTriple_gauge`: the arguments of a term at the transformed base, rotation, boundary field, and form are the transformed
  arguments.
* `boundaryMoveFn_gauge`: the invariance at a real base and a real form.
* `boundaryMoveFn_gauge_guarded`: the invariance at the complex forms of the family.
-/

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal
  RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {S : SeqDom} {π : CubeGrid (SequenceAverages.N0 S)} {j : ℕ} {P : Type*}
  {U₀ : Config N (SequenceAverages.N0 S)} {A D H : Form1 N (SequenceAverages.N0 S)} {W : Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))} {r v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {h : Fin j → Form1 N (SequenceAverages.N0 S)} {h₀ : ℕ} {c C α : ℝ}

omit [NeZero N] in
/-- The form of a move is covariant. -/
theorem moveForm_AdF1 {hG : G.LieInput} (hv : ∀ x, v x ∈ G.carrier) (hH : ∀ ν x, H ν x ∈ G.lieC) :
    moveForm hG S W (AdF1 v H) = AdF1 v (moveForm hG S W H) := by
  have h1 : ∀ ν x, AdF1 v H ν x ∈ G.lieC := fun ν x =>
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (hv x)) (hH ν x)
  rw [moveForm_of_mem h1, moveForm_of_mem hH]
  funext μ x
  show (if (μ, x) ∈ W then Ad (v x) (H μ x) else 0) = Ad (v x) (if (μ, x) ∈ W then H μ x else 0)
  split_ifs
  · rfl
  · exact (map_zero (AdL (v x))).symm

/-- **The arguments of a term at the transformed data** are the transformed arguments. The bonds on which the term reads the boundary
field start at points of the lattices of their scales. -/
theorem boundaryTriple_gauge (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ S) (hG : G.LieInput) (Y : Finset (Site (SequenceAverages.N0 S)))
    (hs : SmallMove G S c U₀ A (moveForm hG S W H) α) (hH : ∀ ν x, H ν x ∈ G.lieC) (hv : ∀ x, v x ∈ G.carrier)
    (hSb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → (i : ℕ) ≤ S.k ∧
      SFCov.ups (hS S) S.mT S.k i (crd S i (S.ef x)) = x) :
    boundaryTriple hG (U₀.gauge v) (AdF1 v A) (AdF1 v D) W Y Sb (v * r) (adForms v h) (AdF1 v H) =
      (PairOn.gauge v (boundaryTriple hG U₀ A D W Y Sb r h H).1, v * (boundaryTriple hG U₀ A D W Y Sb r h H).2.1,
        adForms v (boundaryTriple hG U₀ A D W Y Sb r h H).2.2) := by
  obtain ⟨g1, g2⟩ := K.gauge S hSq U₀ A _ α hs v hv
  have hm : ∀ (U : Config N (SequenceAverages.N0 S)) (E : Form1 N (SequenceAverages.N0 S)),
      moveC (U.gauge v) (aC S • AdF1 v E) = (moveC U (aC S • E)).gauge v := fun U E => by
    refine Eq.trans ?_ (moveC_gauge U v (aC S • E))
    congr 1
    funext ν x
    exact (Ad_smul _ _ _).symm
  have e1 : moveC (moveC (U₀.gauge v) (aC S • AdF1 v A)) (aC S • moveForm hG S W (AdF1 v H)) =
      (moveC (moveC U₀ (aC S • A)) (aC S • moveForm hG S W H)).gauge v := by rw [moveForm_AdF1 hv hH, hm, hm]
  have e2 : moveRotation S (U₀.gauge v) (AdF1 v A) (moveForm hG S W (AdF1 v H)) (v * r) =
      v * moveRotation S U₀ A (moveForm hG S W H) r := by
    funext x
    rw [moveForm_AdF1 hv hH]
    show (pairTransformation S (U₀.gauge v) (gaugeForm S v A) (gaugeForm S v (moveForm hG S W H)) x)⁻¹ * (v x * r x) =
      v x * ((pairTransformation S U₀ A (moveForm hG S W H) x)⁻¹ * r x)
    rw [g1 x]; group
  have e3 : moveField S (U₀.gauge v) (AdF1 v A) (moveForm hG S W (AdF1 v H)) Sb (adForms v h) =
      adForms v (moveField S U₀ A (moveForm hG S W H) Sb h) := by
    funext i μ x
    rw [moveForm_AdF1 hv hH]
    show (if (μ, x) ∈ Sb (i + 1) then fieldTransport S (U₀.gauge v) (gaugeForm S v A) (gaugeForm S v (moveForm hG S W H)) i μ
      (crd S i (S.ef x)) (Ad (v x) (h i μ x)) else Ad (v x) (h i μ x)) = Ad (v x) (if (μ, x) ∈ Sb (i + 1) then
        fieldTransport S U₀ A (moveForm hG S W H) i μ (crd S i (S.ef x)) (h i μ x) else h i μ x)
    split_ifs with hm
    · obtain ⟨hi, hx⟩ := hSb i μ x hm
      have h1 := g2 i hi μ (crd S i (S.ef x)) (h i μ x)
      rw [hx] at h1
      exact h1
    · rfl
  unfold boundaryTriple
  rw [e1, e2, e3, current_gauge_of_mem_carrier (aC S) hG _ hv]
  refine Prod.ext ?_ rfl
  show pairRestrict Y _ = PairOn.gauge v (pairRestrict Y _)
  unfold pairRestrict PairOn.gauge
  congr 1
  funext b
  exact (Ad_add _ _ _).symm

/-- **The invariance at a real form**, over a real base. -/
theorem boundaryMoveFn_gauge (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ S) (hG : G.LieInput)
    {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))}
    {Ω : ℕ → Finset (Site (SequenceAverages.N0 S))} {ρ : BoundaryRadii} {geo : BoundaryGeometry π}
    {Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))} {adm : Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sd adm) {X : Finset π.Idx} (hX : X ∈ 𝒟)
    {F : ScaleForms N (SequenceAverages.N0 S)} (hF : ∀ i μ x, F i μ x ∈ G.lie) {p : P}
    (hs : SmallMove G S c U₀ A (moveForm hG S W H) α) (hA : ∀ ν x, A ν x ∈ G.lie) (hD : ∀ ν x, D ν x ∈ G.lie)
    (hH : ∀ ν x, H ν x ∈ G.lie) (hr : ∀ x, r x ∈ G.carrier) (hh : ∀ i μ x, h i μ x ∈ G.lie) (hv : ∀ x, v x ∈ G.carrier)
    (hSb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) → (i : ℕ) ≤ S.k ∧ SFCov.ups (hS S) S.mT S.k i (crd S i (S.ef x)) = x)
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) →
      (∃ p₁ p₂ : BPt S, BondBlocks S i p₁ p₂ μ (crd S i (S.ef x))) ∧ ‖h i μ x‖ ≤ 1 / 16)
    (hdom : boundaryTriple hG U₀ A D W (B.support X) Sb r h H ∈ B.domain X F p)
    (hdom' : boundaryTriple hG (U₀.gauge v) (AdF1 v A) (AdF1 v D) W (B.support X) Sb (v * r) (adForms v h) (AdF1 v H) ∈
      B.domain X F p) :
    boundaryMoveFn hG B X F p (U₀.gauge v) (AdF1 v A) (AdF1 v D) W Sb (v * r) (adForms v h) (AdF1 v H) =
      boundaryMoveFn hG B X F p U₀ A D W Sb r h H := by
  have hHc : ∀ ν x, H ν x ∈ G.lieC := fun ν x => GaugeGroup.lie_subset_lieC (hH ν x)
  have hm : ∀ ν x, moveForm hG S W H ν x ∈ G.lie := fun ν x => by
    rw [moveForm_of_mem hHc]
    unfold cutForm
    split_ifs
    · exact hH ν x
    · exact GaugeGroup.zero_mem_lie G
  have hw : ∀ x, pairTransformation S U₀ A (moveForm hG S W H) x ∈ G.carrier := K.real S hSq U₀ A _ α hs hA hm
  have hexp : ∀ E : Form1 N (SequenceAverages.N0 S), (∀ ν x, E ν x ∈ G.lie) → ∀ ν x, expU (Complex.I • (aC S • E) ν x) ∈ G.carrier :=
    fun E hE ν x => exp_mem_of_lie G (G.smul_mem_lie (hE ν x) (a0 S))
  have hmem : ∀ ν x, moveC (moveC U₀ (aC S • A)) (aC S • moveForm hG S W H) ν x ∈ G.carrier := fun ν x =>
    G.carrier.mul_mem (hexp _ hm ν x) (G.carrier.mul_mem (hexp _ hA ν x) (hs.gauge ν x))
  have hreal : BoundaryFamily.IsRealArg G (boundaryTriple hG U₀ A D W (B.support X) Sb r h H).1 F
      (boundaryTriple hG U₀ A D W (B.support X) Sb r h H).2.1 (boundaryTriple hG U₀ A D W (B.support X) Sb r h H).2.2 :=
    ⟨fun b => ⟨hmem _ _, hG.add_mem _ (current_mem_lie hG (a0 S) hmem _ _) _ (hD _ _)⟩, hF,
      fun x => G.carrier.mul_mem (G.carrier.inv_mem (hw x)) (hr x), fun i μ x => by
        show (if (μ, x) ∈ Sb (i + 1) then fieldTransport S U₀ A (moveForm hG S W H) i μ (crd S i (S.ef x)) (h i μ x)
          else h i μ x) ∈ G.lie
        split_ifs with hx
        · obtain ⟨⟨p₁, p₂, h1⟩, h2⟩ := hb i μ x hx
          exact K.real_field S hSq U₀ A _ α hs hA hm i p₁ p₂ μ _ h1 _ (hh i μ x) h2
        · exact hh i μ x⟩
  have e := boundaryTriple_gauge (Sb := Sb) (r := r) (h := h) (D := D) K hSq hG (B.support X) hs hHc hv hSb
  rw [e] at hdom'
  unfold boundaryMoveFn
  rw [e]
  exact hB.gauge_invariant X hX F p _ hdom hreal v hv hdom'

/-- **`prop:boundary-potentials-pairs`(ii), the covariance of `Φ_𝐁`** at the complex forms of the family: over a real base
`(U₀, A, D)`, at a rotation with values in `G` and a real boundary field, the function of the move at the data transformed by `v`
takes at `Ad_v𝐇` the value of the function at `𝐇`. Both functions have their arguments in the domain of the term at the forms of the
family. -/
theorem boundaryMoveFn_gauge_guarded {S : SeqDom} {n : ℕ} (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hG : G.LieInput)
    (hle : G.carrier ≤ G.complexified) {π : CubeGrid (SequenceAverages.N0 (oldSeq S n))}
    {U₀ : Config N (SequenceAverages.N0 (oldSeq S n))} {A D : Form1 N (SequenceAverages.N0 (oldSeq S n))}
    {W : Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))}
    {r v : Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {h : Fin j → Form1 N (SequenceAverages.N0 (oldSeq S n))}
    {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))}
    {Ω : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {ρ : BoundaryRadii} {geo : BoundaryGeometry π}
    {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))}
    {adm : Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sb adm) {X : Finset π.Idx} (hX : X ∈ 𝒟)
    {F : ScaleForms N (SequenceAverages.N0 (oldSeq S n))} (hF : ∀ i μ x, F i μ x ∈ G.lie) {p : P}
    (hA : ∀ ν x, A ν x ∈ G.lie) (hD : ∀ ν x, D ν x ∈ G.lie) (hr : ∀ x, r x ∈ G.carrier) (hh : ∀ i μ x, h i μ x ∈ G.lie)
    (hv : ∀ x, v x ∈ G.carrier)
    (hSb : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) → (i : ℕ) ≤ (oldSeq S n).k ∧
      SFCov.ups (hS (oldSeq S n)) (oldSeq S n).mT (oldSeq S n).k i (crd (oldSeq S n) i ((oldSeq S n).ef x)) = x)
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) →
      (∃ p₁ p₂ : BPt (oldSeq S n), BondBlocks (oldSeq S n) i p₁ p₂ μ (crd (oldSeq S n) i ((oldSeq S n).ef x))) ∧
        ‖h i μ x‖ ≤ 1 / 16)
    {Z Zs : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} (hV : ∀ μ x, V μ x ∈ G.carrier) {β ts E : ℝ}
    (hE : 0 < E)
    (hdom : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Z n V β t H →
      FieldBounds S Zs n V β (t * E) H → SmallMove G (oldSeq S n) c U₀ A (cutForm W H) α ∧
        boundaryTriple (S := oldSeq S n) hG U₀ A D W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) r h H ∈ B.domain X F p)
    (hdom' : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ t < ts, FieldBounds S Z n (V.gauge v) β t H →
      FieldBounds S Zs n (V.gauge v) β (t * E) H →
        SmallMove G (oldSeq S n) c (U₀.gauge v) (AdF1 v A) (cutForm W H) α ∧
          boundaryTriple (S := oldSeq S n) hG (U₀.gauge v) (AdF1 v A) (AdF1 v D) W (B.support X)
            (geo.boundaryBondsIn Sb (B.support X)) (v * r) (adForms v h) H ∈ B.domain X F p)
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν x, H ν x ∈ G.lieC) {t : ℝ} (ht : t < ts) (h1 : FieldBounds S Z n V β t H)
    (h2 : FieldBounds S Zs n V β (t * E) H) :
    boundaryMoveFn (S := oldSeq S n) hG B X F p (U₀.gauge v) (AdF1 v A) (AdF1 v D) W (geo.boundaryBondsIn Sb (B.support X)) (v * r)
        (adForms v h) (AdF1 v H) =
      boundaryMoveFn (S := oldSeq S n) hG B X F p U₀ A D W (geo.boundaryBondsIn Sb (B.support X)) r h H := by
  have hAd : ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ ν x, H ν x ∈ G.lieC) → ∀ ν x, AdF1 v H ν x ∈ G.lieC := fun hH ν x =>
    GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer (GaugeGroup.carrier_le_lieCStabilizer (hv x)) (hH ν x)
  have han : ∀ H : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) => AdF1 v H) H := fun H =>
    analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun x => by
      have h1 : AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) => H ν) H :=
        analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := H)) ν
      have h2 : AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) => H ν x) H := analyticAt_pi_iff.1 h1 x
      exact SFBounds.Ad_analyticAt analyticAt_const h2
  refine eq_of_real_guarded (X := Z) (Xs := Zs) (β := β) (ts := ts) (E := E) hV hE
    (Φ₁ := fun H => boundaryMoveFn (S := oldSeq S n) hG B X F p (U₀.gauge v) (AdF1 v A) (AdF1 v D) W
      (geo.boundaryBondsIn Sb (B.support X)) (v * r) (adForms v h) (AdF1 v H))
    (Φ₂ := boundaryMoveFn (S := oldSeq S n) hG B X F p U₀ A D W (geo.boundaryBondsIn Sb (B.support X)) r h)
    (fun H hH t ht hb₁ hb₂ => ?_) (fun H hH t ht hb₁ hb₂ => ?_) (fun H hH t ht hb₁ hb₂ => ?_) hG hH ht h1 h2
  · refine AnalyticAt.comp (g := boundaryMoveFn (S := oldSeq S n) hG B X F p (U₀.gauge v) (AdF1 v A) (AdF1 v D) W
      (geo.boundaryBondsIn Sb (B.support X)) (v * r) (adForms v h)) ?_ (han H)
    exact boundaryMoveFn_analyticAt_of_fieldBounds (α := α) K hSq hG hle hB hX F p
      (fun ν x => GaugeGroup.lie_subset_lieC (G.Ad_mem_lie (hv x) (hD ν x))) (fun x => hle (G.carrier.mul_mem (hv x) (hr x)))
      (fun i μ x hx => ⟨(hb i μ x hx).1, GaugeGroup.lie_subset_lieC (G.Ad_mem_lie (hv x) (hh i μ x)),
        (SmallPlaquettes.norm_Ad_unitary G (hv x) _).le.trans (hb i μ x hx).2⟩) hE hdom' (hAd hH) ht (fieldBounds_gauge (S := S) hv hb₁)
          (fieldBounds_gauge (S := S) hv hb₂)
  · exact boundaryMoveFn_analyticAt_of_fieldBounds (α := α) K hSq hG hle hB hX F p (fun ν x => GaugeGroup.lie_subset_lieC (hD ν x))
      (fun x => hle (hr x)) (fun i μ x hx => ⟨(hb i μ x hx).1, GaugeGroup.lie_subset_lieC (hh i μ x), (hb i μ x hx).2⟩) hE hdom hH ht
        hb₁ hb₂
  · have hHc : ∀ ν x, H ν x ∈ G.lieC := fun ν x => GaugeGroup.lie_subset_lieC (hH ν x)
    obtain ⟨d1, d2⟩ := hdom H hHc t ht hb₁ hb₂
    exact boundaryMoveFn_gauge (S := oldSeq S n) K hSq hG hB hX hF (by rw [moveForm_of_mem (S := oldSeq S n) hHc]; exact d1) hA hD hH hr hh hv hSb hb d2
      (hdom' _ (hAd hHc) t ht (fieldBounds_gauge (S := S) hv hb₁) (fieldBounds_gauge (S := S) hv hb₂)).2

end CoreLean.WilsonLoop

end

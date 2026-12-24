module

public import CoreLean.RetainedWalkUnitsFrame
public import CoreLean.RetainedWalkUnitsBlockConclude
public import CoreLean.RetainedWalkUnitsHolderInput

@[expose] public section

/-! The four clauses for the physical scalar factors at the walk cube. -/
namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SmallFieldDecay SequenceAverages SFBounds SequenceOperators
  PairConcrete SFBox Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

set_option maxHeartbeats 6600000 in
set_option maxRecDepth 4096 in
/-- The scalar walk-units lemma at the actual local inverse and the
partition of unity of the same walk cube. -/
theorem retained_walk_units {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hqD : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Cfg) {c_sf δ Ch β β₀ ε B₀ Bβ₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hCh : 1 ≤ Ch)
    (hB₀ : 0 ≤ B₀) (hBβ₀ : 0 ≤ Bβ₀) (hBβ : 0 ≤ Bβ) (hBε₀ : 0 ≤ Bε₀) (hBεβ : 0 ≤ Bεβ)
    (hUc : ∀ i z, U i z ∈ G.complexified)
    (hW : ∀ w : Bp S, ∀ z ∈ block[w], Wf S U w.1 z ∈ G.complexified ∧
      ∀ X : Mat, ‖Ad (Wf S U w.1 z) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (Wf S U w.1 z)⁻¹ X‖ ≤ 2 * ‖X‖)
    (hCube : RetainedWalkCubeTheorem hG hM hR hme heM (inD_of_inDdir S hM hR hD hqD) hD
      U c_sf δ Ch β₀ ε B₀ Bβ Bε₀ Bεβ)
    (hLip : ∀ x x' : Fin 4 → ℝ,
      |(toDomainsDirichlet S hM hR hD).hpu q x - (toDomainsDirichlet S hM hR hD).hpu q x'| ≤
        Ch * PartitionUnity.dT (toScales S hM hR).hℓ x x' / (toScales S hM hR).s q.1)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hProf : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hProf₂ : ∀ x a b, |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
      PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    (hCh₂ : (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ)^2 ≤ Ch) :
    RetainedWalkUnitsTheorem hG hM hR hme heM hD hqD U δ Ch β β₀ ε B₀ Bβ₀ Bβ Bε₀ Bεβ := by
  let c := cubeC hM hR (q := q)
  let hq := inD_of_inDdir S hM hR hD hqD
  let T := cubeT hM hR hq hme heM
  let Ω := cubeSmallFieldDomain (S := S) hM hR hme heM (r := 0) hq ΩD
  let D := T.ef ⁻¹' Ω
  let h := hWDir S hM hR hD q
  have hDir : scalarCubeDir (S := S) hM hR hme heM hD q = D := by
    simp only [scalarCubeDir, dite_eq_left hqD, D, Ω, cubeSmallFieldDomain, T, hq] <;> rfl
  unfold RetainedWalkUnitsTheorem
  dsimp only
  rw [hDir]
  intro hExp y p hy hp b d κ ν
  obtain ⟨hβ, hβ₀, hβ₁, hε, hε₁⟩ := hExp
  obtain ⟨_, _, _, _, B, u, hu, hFrame, hLocal, hOps, hTr, hProd, hLeib, hDiff⟩ := hCube y p hy hp
  let V : Cfg := RelativeAverage.oneC.gauge u
  let W := AverageHolo.moveC V (truncD T D (AdF1 u B))
  obtain ⟨hUW, hWU⟩ := retained_walk_unit_collar_frame hM hR hme heM hq ΩD U B u hu hFrame
  have hGeo := retained_walk_cube_local_geometry hM hR hme heM hq ΩD
  have hNear (x z : Bp S) (hx : x.1 ∈ tcube S q.1 c 0) (hz : z.1 ∈ tcube S q.1 c 0) := (hCube x z hx hz).1
  have hYP := hNear y p hy hp
  have hPP := hNear p p hp hp
  have hCh₀ := zero_le_one.trans hCh
  have hh (z : Fine) : |h z| ≤ 1 := by
    have H := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg H.1).trans_le H.2
  have hFirst := retained_walk_unit_cutoff_first hM hR hD q hCh₀ hLip
  have hVar (w : Bp S) (x : Fine) (hx : x ∈ block[w]) (z : Fine) (hz : z ∈ block[w]) :=
    retained_walk_unit_cutoff_variation hM hR hD q hCh₀ hLip w x z hx hz
  have hSecond := retained_walk_unit_cutoff_second hM hR hD q hC₁ hProf hC₂ hProf₂ hCh₂
  have hLap (z : Fine) (hz : S.ef z ∈ ΩD) :
      ‖WalkCommutators.lapF (aC S) (fun t => (h t : ℂ)) z‖ ≤ 4 * Ch / (sM S q.1)^2 :=
    (retained_walk_unit_cutoff_laplacian h z (fun i => hSecond true i false i z hz)).trans_eq (by ring)
  have hPrev (i : Fin 4) (z : Fine) (hz : S.ef (z - unit _ i) ∈ ΩD) :=
    retained_walk_unit_cutoff_second_at_previous h i z (hSecond false i true i _ hz)
  have hUN (i : Fin 4) (z : Fine) (w : Bp S) (hw : w.1 ∈ tcube S q.1 c 0) (hz : z ∈ block[w]) (X : Mat) :
      hs (Ad (U i z) X) ≤ 2 * hs X := by
    have hd := dinf_le_half S hz
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc w.1)
    have hzC := walkCube_near_region (hNear w w hw hw) w hw (z := z) (by omega)
    exact ((hLeib true i z h (fun _ => X)).2.2 hzC).2
  have hWS : WBound S (Wf S U) := by
    intro w hw z hz X
    have H := (hW ⟨w, hw⟩ z hz).2 X
    have hl (v : Mat) (hv : ‖v‖ ≤ 2 * ‖X‖) : hs v ≤ 2 * Real.sqrt N * hs X := (hs_le_opNorm (NeZero.pos N) v).trans
      (hv.trans ((mul_le_mul_of_nonneg_left (opNorm_le_sqrt_mul_hs X) (by norm_num)).trans_eq (by ac_rfl)))
    exact ⟨hl _ H.1, hl _ H.2⟩
  have hSmall : ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β₀ ε B₀ Bβ Bε₀ Bεβ := hLocal.bounds.scalar
  have hK : IsUnit (CompressedInverse.ckern (piF0 hG D) (DeltaP T (fun _ => True) logM U 1)) := by
    have H : IsUnit (CompressedInverse.ckern (piF0 hG D) (DeltaP T (fun _ => True) logM W 1)) := hLocal.invertible.1
    unfold CompressedInverse.ckern at H ⊢
    rw [hOps.scalarPrecision]
    exact H
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf hfSupp x hx
    have H := retained_walk_units_pointwise_local hG hM hR hme heM hq hGeo hδ hCh hB₀ hLeib hUc
      y p hy hp x hx hYP hPP h hh hFirst (hLap x) f hf.1 hf.2 hfSupp b κ hUW hOps hSmall
    exact ⟨H.1.trans_eq (by ac_rfl), H.2.1.trans_eq (by ac_rfl), H.2.2.trans_eq (by ac_rfl)⟩
  · intro ζ hζ f hf hfSupp
    have hβOne : β ≤ 1 := hβ₀.trans hβ₁.le
    have H₁ := retained_walk_unit_DF_holder_local hG hM hR hme heM hq hGeo hδ hCh hβ hβOne hβ₀ hB₀ hBβ
      hTr hLeib hDiff y p hy hp hYP h hh hProd hFirst hSecond ζ hζ f hf.1 hfSupp b κ hUW hOps hSmall
    have H₂ := retained_walk_unit_FD_holder_local hG hM hR hme heM hq hGeo hδ hCh hβ hβOne hβ₀ hB₀ hBβ hBεβ
      hTr hLeib hDiff hUc y p hy hp hYP hPP h hh hProd hFirst ζ hζ f hf.1 hfSupp hf.2 b κ hUW hOps hSmall
    have H₃ := retained_walk_unit_Ep_holder_local hG hM hR hme heM hq hGeo hδ hCh hβ hβOne hβ₀ hB₀ hBβ hBεβ
      hTr hLeib hDiff hUc y p hy hp hYP hPP (fun w z hz => (hW w z hz).1) (fun z hz => (hW p z hz).2)
      h hProd hFirst (hVar p) hPrev ζ hζ f hf.1 hfSupp hf.2 hUW hOps hSmall
    exact ⟨H₁.trans_eq (by ac_rfl), H₂.trans_eq (by ac_rfl), H₃.trans_eq (by ring)⟩
  · intro f hf hfSupp
    constructor
    · intro x hx
      have H := retained_walk_units_mixed_pointwise_local hG hM hR hme heM hq hGeo hδ hCh hε.le hε₁
        hB₀ hBβ₀ hBε₀ hLeib hUc y p hy hp hYP hPP (fun z hz => (hW y z hz).2)
        h hh hProd hFirst x hx (hVar y x hx) (hLap x) f hf.1 hfSupp hf.2 b d ν κ hUW hOps hSmall
      exact ⟨H.1.trans_eq (by ac_rfl), H.2.trans_eq (by ac_rfl)⟩
    · intro hβε ζ hζ
      have H := retained_walk_unit_mixed_holder_local hG hM hR hme heM hq hGeo hδ hCh hβ hβ₀ hε.le hβε
        hB₀ hBβ hBε₀ hBεβ hLeib hTr hDiff hUc y p hy hp hYP hPP h hh hProd hFirst hSecond
        ζ hζ f hf.1 hfSupp hf.2 b d κ ν hUW hOps hSmall
      exact H.trans_eq (by ac_rfl)
  · intro g hg f hf hfSupp
    exact retained_walk_units_blockL2_local hG hM hR hme heM hGeo hδ hB₀ hCh hUc hWS y p hy hp
      hNear hLeib hUN h hh hFirst hVar (fun bs ds i j z hz => hSecond ds j bs i z hz)
      g hg f hf.1 hfSupp hf.2 b d κ ν hUW hWU hOps hSmall hK

end

end CoreLean.WalkLocal

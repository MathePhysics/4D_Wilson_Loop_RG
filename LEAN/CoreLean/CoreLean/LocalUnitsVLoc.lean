module

public import CoreLean.LocalUnitsAsopLoc

@[expose] public section

/-! # `lem:local-units`(iii): the locality of `𝒱_□` in the pair

`𝒱_□𝔰 = K(h_□)v − h_□(DPD^*)_□v` at the bonds of `Ω_D`, `v = G_□h_□f_𝔰`, reads `𝐔` on `□̃⁹` (`unitV_loc`): `v` does
(`vectorCubeGreen_loc`, `HL_fSource_loc`); at a bond whose stencil misses `{h_□ ≠ 0}` the commutator vanishes for every
configuration, and at the other bonds it reads the links near the bond and `Q` at the boxes through it
(`vcomm_congr_at`), which lie in `□̃⁹` (`Qseq_local_near`, `layer_center_near_of_box`); `(DPD^*)_□v` at a bond where
`h_□ ≠ 0` reads `𝐔` on `nearD D_□` and at the bond (`projPart_congr`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths BlockFormDirichlet.LayerBump

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The projection part reads `𝐔` on `nearD D` and at the bond**: for `v = π_Dv`, if `𝐔 = 𝐔'` on `nearD D` and at
the bond `(x, μ)`, then `((Asop − Δ_D)v)(x, μ)` is the same at `𝐔` and `𝐔'`. -/
theorem projPart_congr {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (U U' : Config N (SequenceAverages.N0 T)) (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) (hWideD : WideDom T D)
    (hUV : ∀ μ x, x ∈ nearD T D → U μ x = U' μ x) (v : Form1 N (SequenceAverages.N0 T)) (hv : piF1 hG D v = v)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (hx : U μ x = U' μ x) :
    (Asop T hG U - DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')) v μ x =
      (Asop T hG U' - DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')) v μ x := by
  have hag := cube_small_field_operators_agree hG D U U' hRM hn hWideD hUV
  have hv0 : ∀ ν z, z ∉ bondsOf D ν → v ν z = 0 := by
    intro ν z hz
    rw [← hv]
    change (bondsOf D ν).indicator (fun t => piProj hG (v ν t)) z = 0
    exact Set.indicator_of_notMem hz _
  have hDs := Ds1L_frame_eq T hUV (PairConcrete.aC T) hv0
  rw [As_sub_Delta T hG U D, As_sub_Delta T hG U' D]
  show D0L (PairConcrete.aC T) U ((1 - piF0 hG D + PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
      (Ds1L (PairConcrete.aC T) U v)) μ x =
    D0L (PairConcrete.aC T) U' ((1 - piF0 hG D + PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U' 1 D)
      (Ds1L (PairConcrete.aC T) U' v)) μ x
  rw [hDs, hag.projection]
  exact D0L_congr_at _ _ μ x hx

include hme heM in
/-- **(W2), locality of `𝒱_□`**: `𝒱_□` reads `𝐔` on the bonds of `□̃⁹`. -/
theorem unitV_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m') (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (hRMT : 2 * ((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L : ℝ) ≤
      (((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).R *
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) + 4 ≤
      MultiscaleAverages.nn (hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mT
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).k l)
    (hWideD : WideDom (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 9 → x + unit _ μ ∈ enl q 9 → U μ x = U' μ x) :
    unitV (hD := hD) hme heM hG q U = unitV (hD := hD) hme heM hG q U' := by
  classical
  have hs := sM_pos (S := S) q.1
  have hle : ∀ (r : ℕ) x, x ∈ enl q r → r ≤ 9 → x ∈ enl q 9 := fun r x hx hr => by
    have h : dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hx
    have hr' : (r : ℝ) ≤ 9 := by exact_mod_cast hr
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    nlinarith
  have hnear : ∀ w, dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 → w ∈ enl q 9 := fun w hw => by
    show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  have hG' := vectorCubeGreen_loc hme heM hD hG hq hm hRMT hnT hWideD U U'
    (fun μ x hx hx' => hUU μ x (hle 5 x hx (by norm_num)) (hle 5 _ hx' (by norm_num)))
  refine LinearMap.ext fun s => ?_
  funext μ x
  by_cases hb : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
  swap
  · rw [unitV_out hme heM hD hG q U s μ x hb, unitV_out hme heM hD hG q U' s μ x hb]
  rw [unitV_apply hme heM hD hG q U s μ x hb, unitV_apply hme heM hD hG q U' s μ x hb, hG',
    HL_fSource_loc hD q U U' (fun μ x hx hx' => hUU μ x (hle 4 x hx (by norm_num)) (hle 4 _ hx' (by norm_num))) s]
  have hv : piF1 hG (scalarCubeDir (S := S) hM hR hme heM hD q)
      (vectorCubeGreen hM hR hme heM hD hG U' q (HL (hWDir S hM hR hD q) (fSource U' s))) =
      vectorCubeGreen hM hR hme heM hD hG U' q (HL (hWDir S hM hR hD q) (fSource U' s)) :=
    CompressedInverse.P_cinv (piF1_idem hG _) _
  generalize vectorCubeGreen hM hR hme heM hD hG U' q (HL (hWDir S hM hR hD q) (fSource U' s)) = v at hv ⊢
  -- the commutator
  have hK : retainedVectorCommutator hG U (hWDir S hM hR hD q) v μ x =
      retainedVectorCommutator hG U' (hWDir S hM hR hD q) v μ x := by
    by_cases ha : ∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0
    · obtain ⟨z, hz, h0⟩ := ha
      refine vcomm_congr_at hG (hn_of_mM S hmM) U U' _ v μ x (fun κ w hw => ?_) (fun c hc B => ?_)
      · have h1 := stencil_active_near hD hML hz h0 (w := w) (by omega)
        have h2 := stencil_active_near hD hML hz h0 (w := w + unit _ κ) (by
          have := dinf_add_unit_le S w x κ
          omega)
        exact hUU κ w (hnear w (by linarith)) (hnear _ (by linarith))
      · have hxc := stencil_active_near hD hML hz h0 (w := x) (by rw [dinf_self'']; omega)
        have hx : x ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2 := (Finset.mem_filter.1 hc).2.1
        have hEq : (⟨U, 0, 0, 0⟩ : Quad S N).EqOn ⟨U', 0, 0, 0⟩ (enl q 9) :=
          ⟨fun _ _ => rfl, fun μ x hx hx' => ⟨hUU μ x hx hx', rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
        exact Qseq_local_near hD hq hRMS hmM (hn_of_mM S hmM) hEq c
          (layer_center_near_of_box hD hq hRMS hmM c hx (by linarith)) B
    · have h0 : ∀ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z = 0 :=
        fun z hz => not_not.mp fun hh => ha ⟨z, hz, hh⟩
      rw [retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) U v μ x h0,
        retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS (hn_of_mM S hmM) U' v μ x h0]
  -- the projection part
  have hP : ((hWDir S hM hR hD q x : ℝ) : ℂ) • vectorCubeProjectionPart hM hR hme heM hD hG U q v μ x =
      ((hWDir S hM hR hD q x : ℝ) : ℂ) • vectorCubeProjectionPart hM hR hme heM hD hG U' q v μ x := by
    by_cases h0 : hWDir S hM hR hD q x = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    suffices hPP : vectorCubeProjectionPart hM hR hme heM hD hG U q v μ x =
        vectorCubeProjectionPart hM hR hme heM hD hG U' q v μ x by
      rw [hPP]
    have hx0 := near_of_h_ne hD h0 (w := x) (by rw [dinf_self'']; omega)
    have hx1 := near_of_h_ne hD h0 (w := x + unit _ μ) (by
      have := dinf_add_unit x μ
      omega)
    have hxU : U μ x = U' μ x := hUU μ x (hnear x hx0) (hnear _ hx1)
    have hNear : ∀ i (y : Site (SequenceAverages.N0 S)), y ∈ nearD S (scalarCubeDir (S := S) hM hR hme heM hD q) →
        U i y = U' i y := by
      intro i y hy
      refine hUU i y (hle 5 y (nearD_cubeDir_mem hme heM hD hq S hy (by rw [dinf_self'']; omega)) (by norm_num))
        (hle 5 _ (nearD_cubeDir_mem hme heM hD hq S hy ?_) (by norm_num))
      have h := dinf_add_unit y i
      omega
    have h1 := vectorCubeProjectionPart_active (hG := hG) (hM := hM) (hR := hR) (hme := hme) (heM := heM)
      (hD := hD) U q hq
    have h2 := vectorCubeProjectionPart_active (hG := hG) (hM := hM) (hR := hR) (hme := hme) (heM := heM)
      (hD := hD) U' q hq
    dsimp only at h1 h2
    rw [h1, h2]
    exact projPart_congr hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U U' hRMT hnT hWideD hNear v hv μ x hxU
  rw [hK, hP]

end WalkFamilies
end CoreLean

end

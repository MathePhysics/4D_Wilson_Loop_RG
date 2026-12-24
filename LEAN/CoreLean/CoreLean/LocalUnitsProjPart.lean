module

public import CoreLean.LocalUnitsCommBound
public import CoreLean.RetainedGlobalBounds
public import CoreLean.RetainedLandauDivergenceVertexBounds
public import CoreLean.WalkVectorDirichletFactors
public import CoreLean.RetainedCubeSmallField
public import CoreLean.WalkVectorDirichletHolderValue
public import CoreLean.WalkDomDiffGlue

@[expose] public section

/-! # `lem:local-units`(iii): the projection part `h_□D_𝐔P_□D^*_𝐔v` of `𝒱_□`

BALABAN_CORE.tex, l. 10051: "Finally `D^*_𝐔v` is a `0`-form with `a_n²‖D^*_𝐔v‖ ≤ 8 sup a_n²‖∇_𝐔v‖`, and the bound of
`∇P` in `eq:global-bounds` for the local sequence, with the weight `1` and `σ = −2`, gives
`a_n³‖D_𝐔P_□D^*_𝐔v‖ ≤ 8B_gB_d(β)C'a_j³ sup[𝔰]`."

* `Ds1L_frame_eq`: `D^*_𝐔v = D^*_Vv` for `v` on the bonds of `D` if `𝐔 = V` on `nearD D`.
* `projPart_eq_frame`: at a bond `(x, μ)` where `𝐔 = V`, `(DPD^*)_□v(x, μ) = (D_VP_V D^*_Vv)(x, μ)` for `v = π_Dv`: the
  correction `Asop − Δ_D` is `D(1 − π₀ + P)D^*` (`As_sub_Delta`), `P` reads `V` on `nearD D` only
  (`cube_small_field_operators_agree`), and `π₀D^*_Vv = D^*_Vv` (`Ds1L_piF1_fixed`, `V` with values in `G^c`).
* `ds1_value_le`: `a_x²‖D^*_Vv(x)‖ ≤ 8L²A` if the Green norm of `v` is at most `A` and the transports of `V` along
  one bond from a block change norms by at most `2`: a backward difference is a transported forward difference at a
  neighbour, whose spacing is at least `a_x/L` (`landau_near_weight_spacing`).
* `dpd_value_le`: `a_x³‖D_VP_VD^*_Vv(x, μ)‖ ≤ B·8L²A`, the scalar part of `RetainedGlobalGreenClaims` at `σ = −2`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  LatticePaths

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **`D^*_𝐔` reads `𝐔` near the support of the form**: if `v` vanishes off the bonds of `D` and `𝐔 = V` on
`nearD D`, then `D^*_𝐔v = D^*_Vv`. -/
lemma Ds1L_frame_eq (T : SeqDom) {D : Set (Site (SequenceAverages.N0 T))} {U V : Config N (SequenceAverages.N0 T)}
    (hUV : ∀ μ x, x ∈ nearD T D → U μ x = V μ x) (a : ℂ) {v : Form1 N (SequenceAverages.N0 T)}
    (hv0 : ∀ μ z, z ∉ bondsOf D μ → v μ z = 0) : Ds1L a U v = Ds1L a V v := by
  funext x
  show ∑ μ, Dbw a U μ (v μ) x = ∑ μ, Dbw a V μ (v μ) x
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases h : x - unit _ μ ∈ D
  · have hval : U.val ⟨x, μ, false⟩ = V.val ⟨x, μ, false⟩ := by
      simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
      rw [hUV μ (x - unit _ μ) (mem_nearD_of_mem h)]
    simp only [Dbw, hval]
  · have h0 : v μ (x - unit _ μ) = 0 := hv0 μ _ (fun hb => h hb.1)
    simp [Dbw, h0, Ad]

omit [NeZero N] in
/-- `D_𝐔g(x, μ)` reads `𝐔` at the bond `(x, μ)` only. -/
lemma D0L_congr_at {n : ℕ} [NeZero n] (a : ℂ) {U V : Config N n} (g : Form0 N n) (μ : Fin 4) (x : Site n)
    (hx : U μ x = V μ x) : D0L a U g μ x = D0L a V g μ x := by
  show Dfw a U μ g x = Dfw a V μ g x
  simp only [Dfw, hx]

/-- **The values of `D^*_Vv`**: `‖D^*_Vv(x)‖ ≤ 8L²A/a_x²` if the Green norm of `v` at `V` (weight `1`) is at most `A`
and the transports of `V` along paths from the blocks change norms by at most `2`. -/
theorem ds1_value_le (T : SeqDom) (hRM8 : 8 * (T.L : ℝ) ^ 2 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (V : Config N (SequenceAverages.N0 T)) (hTr : ∀ y : Bp T, VectorBlockTransports T V y 2)
    (v : Form1 N (SequenceAverages.N0 T)) {A : ℝ} (hA0 : 0 ≤ A)
    (hFA : landauFieldNorm (S := T) V (fun _ => 1) v ≤ A) (y : Bp T) (x : Site (SequenceAverages.N0 T))
    (hx : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1) :
    vectorBlockSpacing T x ^ 2 * ‖Ds1L (PairConcrete.aC T) V v x‖ ≤ 8 * (T.L : ℝ) ^ 2 * A := by
  have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hsx := vectorBlockSpacing_pos T x
  have hOne : landauWeightOfRate (S := T) 0 (fun _ => 1) := one_weightOfRate T le_rfl
  have hterm : ∀ μ, vectorBlockSpacing T x ^ 2 * ‖Dbw (PairConcrete.aC T) V μ (v μ) x‖ ≤ 2 * ((T.L : ℝ) ^ 2 * A) := by
    intro μ
    rw [WalkFamilies.Dbw_eq_neg_Ad_Dfw, norm_neg]
    -- the transport along the backward bond
    have hdin : Blocks.dinf x y.1 < T.L ^ T.toDomSeq.sc y.1 := by
      have h := SFBounds.dinf_lt_of_blk T hx
      exact_mod_cast h
    have hlen : ([⟨x, μ, false⟩] : List (Bond (SequenceAverages.N0 T))).length ≤ T.L ^ T.toDomSeq.sc y.1 := by
      simp only [List.length_singleton]
      exact Nat.one_le_pow _ _ T.Lpos
    have htr := hTr y x [⟨x, μ, false⟩] (Or.inl hdin) ⟨rfl, trivial⟩ hlen
      (Dfw (PairConcrete.aC T) V μ (v μ) (x - unit _ μ))
    rw [LatticePaths.hol_cons, LatticePaths.hol_nil, mul_one] at htr
    have htr' : ‖Ad (V μ (x - unit _ μ))⁻¹ (Dfw (PairConcrete.aC T) V μ (v μ) (x - unit _ μ))‖ ≤
        2 * ‖Dfw (PairConcrete.aC T) V μ (v μ) (x - unit _ μ)‖ := by
      simpa [Config.val] using htr
    -- the forward difference at the neighbour
    have h1 := landauValue_sample_le (S := T) (fun _ => 1) (-2)
      (fun j : Fin 4 × Fin 4 => Dfw (PairConcrete.aC T) V j.1 (v j.2)) (μ, μ) (x - unit _ μ)
    have h2 : landauValueNorm (S := T) (fun _ => 1) (-2)
        (fun j : Fin 4 × Fin 4 => Dfw (PairConcrete.aC T) V j.1 (v j.2)) ≤
        landauFieldNorm (S := T) V (fun _ => 1) v := le_max_right _ _
    have hw : landauSiteWeight (S := T) (fun _ => 1) (x - unit _ μ) = 1 := rfl
    rw [hw, one_mul, show (-(-2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    have h3 : vectorBlockSpacing T (x - unit _ μ) ^ 2 *
        ‖Dfw (PairConcrete.aC T) V μ (v μ) (x - unit _ μ)‖ ≤ A := h1.trans (h2.trans hFA)
    -- the spacings of neighbours
    have hsp := (landau_near_weight_spacing (S := T) le_rfl hRM8 (fun _ => 1) hOne x (x - unit _ μ)
      ((d1_sub_unit_le x μ).trans (by norm_num))).2
    have hsm := vectorBlockSpacing_pos T (x - unit _ μ)
    have hsq : vectorBlockSpacing T x ^ 2 ≤ (T.L : ℝ) ^ 2 * vectorBlockSpacing T (x - unit _ μ) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hsx.le hsp 2
    have hD0 := norm_nonneg (Dfw (PairConcrete.aC T) V μ (v μ) (x - unit _ μ))
    calc vectorBlockSpacing T x ^ 2 *
          ‖Ad (V μ (x - unit _ μ))⁻¹ (Dfw (PairConcrete.aC T) V μ (v μ) (x - unit _ μ))‖
        ≤ vectorBlockSpacing T x ^ 2 * (2 * ‖Dfw (PairConcrete.aC T) V μ (v μ) (x - unit _ μ)‖) :=
          mul_le_mul_of_nonneg_left htr' (by positivity)
      _ ≤ (T.L : ℝ) ^ 2 * vectorBlockSpacing T (x - unit _ μ) ^ 2 *
            (2 * ‖Dfw (PairConcrete.aC T) V μ (v μ) (x - unit _ μ)‖) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 2 * ((T.L : ℝ) ^ 2 * (vectorBlockSpacing T (x - unit _ μ) ^ 2 *
            ‖Dfw (PairConcrete.aC T) V μ (v μ) (x - unit _ μ)‖)) := by ring
      _ ≤ 2 * ((T.L : ℝ) ^ 2 * A) := by
          have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (T.L : ℝ) ^ 2)
          linarith
  have hsum : ‖Ds1L (PairConcrete.aC T) V v x‖ ≤ ∑ μ, ‖Dbw (PairConcrete.aC T) V μ (v μ) x‖ := by
    show ‖∑ μ, Dbw (PairConcrete.aC T) V μ (v μ) x‖ ≤ _
    exact norm_sum_le _ _
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ vectorBlockSpacing T x ^ 2)
  rw [Finset.mul_sum] at hmul
  refine hmul.trans ((Finset.sum_le_sum fun μ _ => hterm μ).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/-- **The bound of `D_VP_VD^*_Vv`** (core l. 10051): with the global bounds of `eq:global-bounds` at `V`
(`RetainedGlobalGreenClaims`, weight `1`, `σ = −2`), `a_x³‖(D_VP_VD^*_Vv)(x, μ)‖ ≤ B·8L²A` for `v = π_Dv` whose Green
norm at `V` is at most `A`. -/
theorem dpd_value_le {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (Ω : Set (Tor (ellT T.L T.mT)))
    (V : Config N (SequenceAverages.N0 T)) {r B : ℝ} (hr : 0 ≤ r)
    (hGreen : RetainedGlobalGreenClaims (S := T) hG Ω V r B)
    (hRM8 : 8 * (T.L : ℝ) ^ 2 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hVc : ∀ μ x, V μ x ∈ G.complexified) (hTr : ∀ y : Bp T, VectorBlockTransports T V y 2)
    (v : Form1 N (SequenceAverages.N0 T)) (hv : piF1 hG (T.ef ⁻¹' Ω) v = v) {A : ℝ} (hA0 : 0 ≤ A)
    (hFA : landauFieldNorm (S := T) V (fun _ => 1) v ≤ A) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) :
    vectorBlockSpacing T x ^ 3 *
        ‖D0L (PairConcrete.aC T) V (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (T.ef ⁻¹' Ω)
          (Ds1L (PairConcrete.aC T) V v)) μ x‖ ≤ B * (8 * (T.L : ℝ) ^ 2 * A) := by
  have hM0 : 0 ≤ 8 * (T.L : ℝ) ^ 2 * A := by positivity
  -- the input `f = D^*_Vv`
  have hfix := Ds1L_piF1_fixed hG T V hVc (PairConcrete.aC T) (T.ef ⁻¹' Ω) hv
  have hf : ∀ z, Ds1L (PairConcrete.aC T) V v z ∈ G.lieC := by
    intro z
    rw [← hfix]
    change (T.ef ⁻¹' Ω).indicator (fun t => piProj hG (Ds1L (PairConcrete.aC T) V v t)) z ∈ G.lieC
    by_cases hz : z ∈ T.ef ⁻¹' Ω
    · rw [Set.indicator_of_mem hz]
      exact proj_mem hG _
    · rw [Set.indicator_of_notMem hz]
      exact (G.lieCSubmodule hG).zero_mem
  have hin : RetainedWeightedValueBound (S := T) (fun _ => 1) (-2)
      (fun _ : Unit => Ds1L (PairConcrete.aC T) V v) (8 * (T.L : ℝ) ^ 2 * A) := by
    intro y _ z hz
    have h := ds1_value_le T hRM8 V hTr v hA0 hFA y z hz
    have hsc : T.toDomSeq.sc z = T.toDomSeq.sc y.1 := SFBounds.sc_of_mem_blk T y.2 hz
    have hsp : a0 T * aB T y = vectorBlockSpacing T z := by
      rw [vectorBlockSpacing, aB, hsc]
    have hpos := vectorBlockSpacing_pos T z
    rw [one_mul, hsp, Real.rpow_neg hpos.le, Real.rpow_two, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hpos 2),
      mul_comm]
    exact h
  obtain ⟨-, -, -, -, hout⟩ := hGreen.scalar (fun _ => 1) (one_weightOfRate T (by positivity)) (-2) (by norm_num)
    (Ds1L (PairConcrete.aC T) V v) (8 * (T.L : ℝ) ^ 2 * A) hM0 hf hin
  let y : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
  have hxy : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1 := SFBounds.mem_blk_bc T x
  have h := hout y μ x hxy
  have hsc : T.toDomSeq.sc x = T.toDomSeq.sc y.1 := SFBounds.sc_of_mem_blk T y.2 hxy
  have hsp : a0 T * aB T y = vectorBlockSpacing T x := by
    rw [vectorBlockSpacing, aB, hsc]
  have hpos := vectorBlockSpacing_pos T x
  rw [one_mul, hsp, show (-2 : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
    ← div_eq_inv_mul, le_div_iff₀ (pow_pos hpos 3), mul_comm] at h
  exact h

/-- **The projection part at the frame, for a sequence `T`**: for `v = π_Dv`, `V` with values in `G^c` agreeing with
`𝐔` on `nearD D`, and a bond where `𝐔 = V`: `((Asop − Δ_D)v)(x, μ) = (D_VP_VD^*_Vv)(x, μ)`. -/
theorem projPart_generic {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (U V : Config N (SequenceAverages.N0 T)) (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) (hWideD : WideDom T D)
    (hUV : ∀ μ x, x ∈ nearD T D → U μ x = V μ x) (hVc : ∀ μ x, V μ x ∈ G.complexified)
    (v : Form1 N (SequenceAverages.N0 T)) (hv : piF1 hG D v = v) (μ : Fin 4) (x : Site (SequenceAverages.N0 T))
    (hx : U μ x = V μ x) :
    (Asop T hG U - DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')) v μ x =
      D0L (PairConcrete.aC T) V (PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D
        (Ds1L (PairConcrete.aC T) V v)) μ x := by
  have hag := cube_small_field_operators_agree hG D U V hRM hn hWideD hUV
  have hv0 : ∀ ν z, z ∉ bondsOf D ν → v ν z = 0 := by
    intro ν z hz
    rw [← hv]
    change (bondsOf D ν).indicator (fun t => piProj hG (v ν t)) z = 0
    exact Set.indicator_of_notMem hz _
  have hDs := Ds1L_frame_eq T hUV (PairConcrete.aC T) hv0
  have hfix := Ds1L_piF1_fixed hG T V hVc (PairConcrete.aC T) D hv
  rw [As_sub_Delta T hG U D]
  show D0L (PairConcrete.aC T) U ((1 - piF0 hG D + PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D)
    (Ds1L (PairConcrete.aC T) U v)) μ x = _
  rw [hDs, LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply, hfix, sub_self, zero_add, hag.projection]
  exact D0L_congr_at _ _ μ x hx

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

include hme heM in
/-- **The projection part of the unit at the frame** (core l. 10047, `𝒱_□`): for `v = π_Dv` on the Dirichlet domain
`D` of the local sequence of `□`, a configuration `V` with values in `G^c` which agrees with `𝐔` on `nearD D`, and a
bond `(x, μ)` where `𝐔 = V`, `((Asop − Δ_D)_□v)(x, μ) = (D_VP_VD^*_Vv)(x, μ)`. -/
theorem projPart_eq_frame {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hRM : 2 * ((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L : ℝ) ≤
      (((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).R *
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) + 4 ≤
      MultiscaleAverages.nn (hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mT
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).k l)
    (hWideD : WideDom (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (U V : Config N (SequenceAverages.N0 S))
    (hUV : ∀ μ x, x ∈ nearD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q) → U μ x = V μ x)
    (hVc : ∀ μ x, V μ x ∈ G.complexified) (v : Form1 N (SequenceAverages.N0 S))
    (hv : piF1 hG (scalarCubeDir (S := S) hM hR hme heM hD q) v = v)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : U μ x = V μ x) :
    vectorCubeProjectionPart hM hR hme heM hD hG U q v μ x =
      D0L (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V
        (PsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
          (fun W => LogM (W : Mat)) V 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
          (Ds1L (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V v)) μ x := by
  have h1 := vectorCubeProjectionPart_active (hG := hG) (hM := hM) (hR := hR) (hme := hme) (heM := heM) (hD := hD)
    U q hq
  dsimp only at h1
  rw [h1]
  exact projPart_generic hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
    (scalarCubeDir (S := S) hM hR hme heM hD q) U V hRM hn hWideD hUV hVc v hv μ x hx

end WalkFamilies
end CoreLean

end

import CoreLean.WalkVectorDirichletEllipticTranspose

/-! Transfer of the transposed elliptic bound to the original walk blocks. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable (q : (WalkBridge.toScales S hM hR).Idx)
variable (hq : (toDomainsDirichlet S hM hR hD).InD q)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

set_option maxHeartbeats 2800000 in
-- The averaging box scale lies within one layer of the observation site.
include hq in
/-- The elliptic cutoff commutator only reads the source within twice
the cube radius of the center of the walk cube. -/
theorem vector_dirichlet_elliptic_source_local
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (J J' : Forms)
    (hJ : ∀ i x, dist (S.ef x) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 → J i x = J' i x) :
    let H := HL (hWDir S hM hR hD q)
    H (Asop S hG U J) - Asop S hG U (H J) = H (Asop S hG U J') - Asop S hG U (H J') := by
  dsimp only
  let h := hWDir S hM hR hD q
  let H : Module.End ℂ Forms := HL h
  let W := J - J'
  let s := sM S q.1
  let η := eta S.L S.k
  let L := (S.L : ℝ)
  let c := cubeC (S := S) hM hR (q := q)
  let hqt := inD_of_inDdir S hM hR hD hq
  have hs : 0 < s := sM_pos (S := S) q.1
  have hη : 0 < η := eta_pos (k := S.k) S.Lpos
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hpow : 1 ≤ L ^ (q.1 : ℕ) := one_le_pow₀ hL
  have hsize : 2 * L ^ ((q.1 : ℕ) + 2) * η ≤ s := by
    have he : s = (L ^ S.mM * L ^ (q.1 : ℕ)) * η := by
      dsimp only [s, sM, sp, L, η]
      push_cast
      ring
    rw [he, pow_add]
    have hu : 12 * L ^ 2 ≤ L ^ S.mM := by dsimp only [L]; exact_mod_cast hML
    have hs' := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ L ^ (q.1 : ℕ) * η)
    have hnon : 0 ≤ L ^ (q.1 : ℕ) * L ^ 2 * η := by positivity
    nlinarith
  have h2η : 2 * η ≤ s := by
    have hp : 1 ≤ L ^ ((q.1 : ℕ) + 2) := one_le_pow₀ hL
    apply le_trans ?_ hsize
    nlinarith [mul_le_mul_of_nonneg_right hp hη.le]
  have hzero (i : Fin 4) (x : Fine) (hx : dist (S.ef x) c ≤ 2 * s) : W i x = 0 := by
    change J i x - J' i x = 0
    rw [hJ i x hx, sub_self]
  have hcut (x : Fine) (hx : h x ≠ 0) : dist (S.ef x) c < 2 / 3 * s := by
    apply lt_of_not_ge fun hfar => hx (hWDir_support S hM hR hD q ?_)
    have he : dT (WalkBridge.toScales S hM hR).hℓ (WalkBridge.lift S x)
        (cen ((WalkBridge.toScales S hM hR).s q.1) q.2) = dist (S.ef x) c := by
      rw [dT_eq, dist_eq_norm]
      rfl
    rwa [he]
  have hdist (x z : Fine) : dist (S.ef z) c ≤ (Blocks.dinf z x : ℝ) * η + dist (S.ef x) c := by
    have hh := dist_triangle (S.ef z) (S.ef x) c
    have he : dist (S.ef z) (S.ef x) = (Blocks.dinf z x : ℝ) * η := by
      rw [dist_eq_norm]
      exact norm_emb_sub S.Lpos (SequenceAverages.N0_eq S) z x
    rwa [he] at hh
  have hf (i : Fin 4) (x : Fine) :
      (H (Asop S hG U W) - Asop S hG U (H W)) i x = 0 := by
    by_cases hx : dist (S.ef x) c ≤ s
    · have hnear (z : Fine) (hz : Blocks.dinf z x ≤ 2) : dist (S.ef z) c ≤ 2 * s := by
        have hd : (Blocks.dinf z x : ℝ) ≤ 2 := by exact_mod_cast hz
        linarith only [hdist x z, mul_le_mul_of_nonneg_right hd hη.le, hx, h2η]
      have hbox (q' : ℕ × Fine × Fin 4) (hq' : q' ∈ QB S) (hxq : (x, i) ∈ Bq S q'.1 q'.2.1 q'.2.2)
          (b : Fine × Fin 4) (hb : b ∈ Bq S q'.1 q'.2.1 q'.2.2) : dist (S.ef b.1) c ≤ 2 * s := by
        have hx' : x ∈ Xc S q'.1 q'.2.1 q'.2.2 := (Finset.mem_filter.mp hxq).2.1
        have hb' : b.1 ∈ Xc S q'.1 q'.2.1 q'.2.2 := (Finset.mem_filter.mp hb).2.1
        have hqsc := Xc_scale S hRMS hq' hx'
        have hsc := sc_le_of_near hM hR hqt (x := x) (by change dist (S.ef x) c ≤ 10 * s; linarith)
        have hqle : q'.1 ≤ (q.1 : ℕ) + 2 := by omega
        have hd : (Blocks.dinf b.1 x : ℝ) ≤ 2 * L ^ q'.1 := by
          dsimp only [L]
          exact_mod_cast dinf_Xc_pair S hb' hx'
        have hd' := hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hqle) (by norm_num))
        have hp := mul_le_mul_of_nonneg_right hd' hη.le
        linarith only [hdist x b.1, hx, hp, hsize]
      have hA := Asop_zero_near S hG hn U W x i (fun j z hz => hzero j z (hnear z hz))
        (fun q' hq' hxq b hb => hzero b.2 b.1 (hbox q' hq' hxq b hb))
      have hHW (j z) (hz : dist (S.ef z) c ≤ 2 * s) : H W j z = 0 := by
        change (h z : ℂ) • W j z = 0
        rw [hzero j z hz, smul_zero]
      have hAH := Asop_zero_near S hG hn U (H W) x i (fun j z hz => hHW j z (hnear z hz))
        (fun q' hq' hxq b hb => hHW b.2 b.1 (hbox q' hq' hxq b hb))
      change (h x : ℂ) • Asop S hG U W i x - Asop S hG U (H W) i x = 0
      rw [hA, hAH, smul_zero, sub_zero]
    · exact K_far_of_support hM hR hqt hG hML hRMS hn U h hcut W i (lt_of_not_ge hx)
  have hz : H (Asop S hG U W) - Asop S hG U (H W) = 0 :=
    funext fun i => funext fun x => hf i x
  dsimp only [W] at hz
  simp only [map_sub] at hz
  exact sub_eq_zero.mp (by
    change (H (Asop S hG U J) - Asop S hG U (H J)) -
      (H (Asop S hG U J') - Asop S hG U (H J')) = 0
    convert hz using 1
    abel)

set_option maxHeartbeats 4500000 in
-- Restrict the source to the cube region before using the local block estimate.
include hq in
/-- The transposed elliptic bound with a source in one block of the
original sequence and decay in the original weighted block distance. -/
theorem vector_dirichlet_transposed_elliptic_bound
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hM2 : 2 ≤ S.mM) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM)
    (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hFine : 1 < SequenceAverages.N0 S)
    (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    {Bv Bg ρ C H K α C₁ C₂ : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hJ : ∀ i x, ‖J i x‖ ≤ H)
    (hU : ∀ j z Z, ‖Ad (U j z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U j z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h1 : 0 ≤ C₁) (hC₁ : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (h2 : 0 ≤ C₂)
    (hC₂ : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hα : 0 ≤ α) (hα' : α ≤ 1 / 512) (hω : 10 * α * (S.L : ℝ) ≤ 1 / 48)
    (X : Forms) (g : Fine → GLN) (hg : ∀ z, (g z : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := scalarCubeDir hM hR hme heM hD q
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let h := hWDir S hM hR hD q
    let r := ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    let k₁ := 776 * max C₁ 3 * S.L + 3
    let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ) ^ 2
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let B := 4 * k₂ * (S.L : ℝ) ^ 2 +
      ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (10 * α * S.L) + 768 * N * K ^ 2 * S.L) * k₁ * S.L
    (18 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) →
    0 ≤ r → ρ ≤ 7 / 8 * dsf1 T N → ClippedVectorKernel T U F Bv Bg →
    WideDom T D → RegFieldOn T D X α →
    (∀ μ z, z ∈ nearD T D → U μ z = (cfgX X).gauge g μ z) →
    (∀ (F : Form1 N (SequenceAverages.N0 T)) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
      q ∈ QB T → ‖Qat T U F q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖F b.2 b.1‖) →
    (∀ p : Bp T, ∑ y : Bp T, Real.exp (-(r * T.dF p.1 y.1)) ≤ C) →
    ∀ p : Bp S, (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ k z, ‖HL h (F (HL h (Asop S hG U J) - Asop S hG U (HL h J))) k z‖ ≤
        ((12 * k₁ * S.L * Real.exp (2 * ρ * (8 * S.L + 2)) +
          (S.L : ℝ) ^ 2 * B * Real.exp (2 * r * (16 * S.L + 4))) / (S.L : ℝ) ^ S.mM) *
          V * C * H * Real.exp (2 * r) * Real.exp (-(r * S.dF (bc S.toDomSeq z) p.1)) := by
  classical
  dsimp only
  intro hRMT hr hρ' hKernel hwide hX hagree hQ hsum p hsrc k z
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let r := ρ - 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ))
  let h := hWDir S hM hR hD q
  let Hq : Module.End ℂ Forms := HL h
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let c := cubeC (S := S) hM hR (q := q)
  let s := sM S q.1
  let J' : Forms := fun i x => if dist (S.ef x) c ≤ 2 * s then J i x else 0
  have hs : 0 < s := sM_pos (S := S) q.1
  have hJ' (i x) : ‖J' i x‖ ≤ H := by
    dsimp only [J']
    split_ifs
    · exact hJ i x
    · simpa only [norm_zero] using hH
  have hloc (i x) (hx : dist (S.ef x) c ≤ 2 * s) : J i x = J' i x :=
    (ite_eq_left hx).symm
  have he := vector_dirichlet_elliptic_source_local hG hM hR hD q hq hML hRMS hn U J J' hloc
  change ‖Hq (F (Hq (Asop S hG U J) - Asop S hG U (Hq J))) k z‖ ≤ _
  rw [he]
  have hpos : 0 ≤ max C₁ 3 := le_max_of_le_right (by norm_num)
  by_cases hz : J' = 0
  · rw [hz]
    simp only [map_zero, sub_zero, Pi.zero_apply, norm_zero]
    positivity
  · have hnz : ∃ i x, J' i x ≠ 0 := by
      by_contra h
      push Not at h
      exact hz (funext fun i => funext fun x => h i x)
    have hb (i : Fin 4) (x : Fine) (hx : J' i x ≠ 0) : bc T.toDomSeq x = p.1 := by
      have hnear : dist (S.ef x) c ≤ 2 * s := by
        by_contra hn'
        exact hx (ite_eq_right hn')
      have hbc : bc S.toDomSeq x = p.1 := by
        by_contra hne
        exact hx ((hloc i x hnear).symm.trans (hsrc i x hne))
      exact (bc_local_eq hM hR hqt hme heM (hnear.trans (by linarith))).trans hbc
    obtain ⟨i, x, hx⟩ := hnz
    have hp : p.1 ∈ detB T.toDomSeq := (hb i x hx) ▸ bc_mem_detB T x
    let p' : Bp T := ⟨p.1, hp⟩
    have hsrc' (i : Fin 4) (x : Fine) (hx : bc T.toDomSeq x ≠ p'.1) : J' i x = 0 := by
      by_contra hh
      exact hx (hb i x hh)
    have hbd := vector_dirichlet_transposed_elliptic_single hM hR hme heM hD q hG hq
      hM2 hML hRMS hn hFine U J' hBv hBg hρ hC hH hK hJ' hU h1 hC₁ h2 hC₂
      hα hα' hω X g hg hRMT hr hρ' hKernel hwide hX hagree hQ p' (hsum p') hsrc' k z
    refine hbd.trans ?_
    have hd₁ : S.dF z p.1 ≤ T.dF z p'.1 :=
      dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) z p.1
    have hd₂ := dF_bc_le (S := S) z
    rw [S.dF_comm z (bc S.toDomSeq z)] at hd₂
    have htri := S.dF_triangle (bc S.toDomSeq z) z p.1
    have ht : S.dF (bc S.toDomSeq z) p.1 ≤ 2 + T.dF z p'.1 := by linarith
    have hdecay : Real.exp (-(r * T.dF z p'.1)) ≤
        Real.exp (2 * r) * Real.exp (-(r * S.dF (bc S.toDomSeq z) p.1)) := by
      rw [← Real.exp_add]
      have hw := mul_le_mul_of_nonneg_left ht (show 0 ≤ r from hr)
      exact Real.exp_le_exp.mpr (by linarith only [hw])
    let L := (S.L : ℝ)
    let k₁ := 776 * max C₁ 3 * L + 3
    let k₂ := (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2
    let B := 4 * k₂ * L ^ 2 +
      ((120 + 504 * ((N : ℝ) * Real.sqrt N)) * (10 * α * L) + 768 * N * K ^ 2 * L) * k₁ * L
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let A := ((12 * k₁ * L * Real.exp (2 * ρ * (8 * L + 2)) +
      L ^ 2 * B * Real.exp (2 * r * (16 * L + 4))) / L ^ S.mM) * V * C * H
    have hA : 0 ≤ A := by dsimp only [A, L, B, V, k₁, k₂]; positivity
    change A * Real.exp (-(r * T.dF z p'.1)) ≤
      A * Real.exp (2 * r) * Real.exp (-(r * S.dF (bc S.toDomSeq z) p.1))
    exact (mul_le_mul_of_nonneg_left hdecay hA).trans_eq (mul_assoc _ _ _).symm

end WalkLocal
end CoreLean

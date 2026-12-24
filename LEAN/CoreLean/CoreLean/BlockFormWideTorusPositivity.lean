module

public import CoreLean.BlockFormTorusOperatorPositivity
public import CoreLean.PropagatorsCorScalarPositivity
public import CoreLean.WalkClippedVectorPositivity
public import CoreLean.WalkVectorDirichletWideLeftL2
public import CoreLean.WideRealBlockTransports

@[expose] public section

/-! Positivity with the real wide-field walk inputs discharged. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom WalkBridge WalkLocal SFBounds SequenceAverages SequenceOperators
  SequenceSymmetry ConcretePairing CompressedInverse PairConcrete SmallFieldBlocks SequenceIndex
  BlockHolonomies LayerBump
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem rowBox_subset_wide {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (b : LBond S) (hb : 0 < b.scale) : rowBox S b ⊆ S.ef ⁻¹' ΩD := by
  intro x hx
  by_cases h₁ : b.scale = 1
  · let z := crd S 0 (center S b)
    have hz : S.ef z = center S b := ef_crd0 S (T_zero_of_mem S (center_mem_lattice S b))
    apply hWide x z
    · rw [hz, ← h₁]
      exact center_mem_layer S b
    · have hd := rowBox_dist S b hx
      change dist (S.ef x) (center S b) ≤ 2 * sp S.L S.k b.scale at hd
      rw [← hz, dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S), h₁, SeqDom.sp_succ] at hd
      simp only [sp, pow_zero, one_mul] at hd
      rw [← mul_assoc] at hd
      have h := (mul_le_mul_iff_of_pos_right (eta_pos (k := S.k) S.Lpos)).mp hd
      exact (by exact_mod_cast h : Blocks.dinf x z ≤ 2 * S.L).trans (by omega)
  · have hp := rowBox_mem_prev S hRM b hx
    apply hWide x x (S.Ω_anti (show 1 ≤ b.scale - 1 by omega) hp)
    rw [dinf_self'' S]
    omega

/-- The wide plaquette bound in the spacing of each retained layer. -/
theorem wide_scaled_plaquettes {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))}
    {G : GaugeGroup N} (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α)
    (h320 : 320 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM * α ≤ 1)
    (hReg : S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S ΩD)) :
    ∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j ∩ S.ef ⁻¹' ΩD)
      (30 * (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ S.mM * α * (a0 S / sp S.L S.k j) ^ 2) := by
  intro j _ i k x hx
  have hp := wide_plaquettes_retained hWide hRM hα h320 hReg i k
    ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
    ⟨mem_nearD_of_mem hx.1.2, mem_nearD_of_mem hx.2.1.2,
      mem_nearD_of_mem hx.2.2.1.2, mem_nearD_of_mem hx.2.2.2.2⟩
  have hsp : a0 S / sp S.L S.k j = ((S.L : ℝ) ^ j)⁻¹ := by
    change eta S.L S.k / ((S.L : ℝ) ^ j * eta S.L S.k) = _
    field_simp [(eta_pos (k := S.k) S.Lpos).ne']
  rwa [hsp, inv_pow, ← div_eq_mul_inv]
-- The common real-field thresholds feed the local inverses and both compressed series.
/-- Wide gauge fields have the three retained inverses. The five operators
in the existence clause are symmetric on the retained spaces and strictly
positive on retained real forms. -/
theorem retained_propagators_positive_of_wide_gauge (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ mW : ℕ, ∃ aW : ℝ, 0 < aW ∧
      ∀ S : SeqDom, S.L = L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ ΩD : Set (Tor (ellT S.L S.mT)),
          (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
          ∀ α : ℝ, 0 ≤ α → S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S ΩD) →
          (S.L : ℝ) ^ S.mM * α ≤ aW →
          let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, S.ef ⁻¹' ΩD⟩
          let A := DeltaP S d.inN d.log U 1
          let F := Gp S hG d.inN d.log U 1 d.ΩD
          let M := Mop F (Qpseq S d.inN d.log U) (QpseqStar S d.inN d.log U)
          let P := piF1 hG d.ΩD
          let Δ := DeltaAD S hG d.inN d.log U 1 d.ΩD (aC_ne S)
          let K := cinv P Δ
          UnitG' S hG d ∧ UnitMD S hG d ∧ IsUnit (ckern P Δ) ∧
          (∀ f g, pairForm0 (aC S) (A f) g = pairForm0 (aC S) f (A g) ∧
            pairForm0 (aC S) (F f) g = pairForm0 (aC S) f (F g)) ∧
          (∀ μ ν, pairB S N (M μ) ν = pairB S N μ (M ν)) ∧
          (∀ f g, P f = f → P g = g → pairForm1 (aC S) (Δ f) g = pairForm1 (aC S) f (Δ g) ∧
            pairForm1 (aC S) (K f) g = pairForm1 (aC S) f (K g)) ∧
          (∀ f, piF0 hG d.ΩD f = f → (∀ x, f x ∈ G.lie) → f ≠ 0 →
            0 < (pairForm0 (aC S) (A f) f).re ∧ 0 < (pairForm0 (aC S) (F f) f).re) ∧
          (∀ μ, piB S hG d.ΩD μ = μ → (∀ b, μ b ∈ G.lie) → μ ≠ 0 →
            0 < (pairB S N (M μ) μ).re) ∧
            ∀ f : Form1 N (SequenceAverages.N0 S), P f = f → (∀ i z, f i z ∈ G.lie) → f ≠ 0 →
              0 < (pairForm1 (aC S) (K f) f).re ∧ 0 < (pairForm1 (aC S) (Δ f) f).re := by
  classical
  obtain ⟨mC, eC, wC, _, _, aC₀, _, _, _, haC, _, _, _, hC⟩ :=
    retained_vector_walk_contraction_and_series G hGc hG hconn L hL
  obtain ⟨mH, eH, wH, _, _, aH, haH, hHalf⟩ :=
    retained_vector_walk_left_series_and_remainder_l2 G hGc hG hconn L hL
  obtain ⟨mE, _, aE, _, _, haE, _, _, hEl⟩ :=
    retained_vector_walk_elliptic_data_of_boundary G hGc hG hconn L hL
  obtain ⟨mP, _, aP, haP, hPos⟩ := clipped_cube_vector_real_positive G hGc hG hconn L hL
  obtain ⟨cW, hcW, hRealW⟩ := Wf_mem_G_of_scaled_plaquettes_on ((L - 1) / 2) (by omega) G hGc
  obtain ⟨cQ, hcQ, hRealQ⟩ := Qseq_mem_lie_of_plaquettes_uniform_on G hGc hG L hL
  let m := max (max mC mH) (max mE mP)
  let e₀ := max eC eH
  let w := max (max (m + 5) (e₀ + 1)) (max wC wH)
  let C := 20 * (L : ℝ) ^ 3
  let aF := min ((1 / 32) / C) (aP / (18 * (L : ℝ) ^ 2 * C))
  let a := min aF (min (min aC₀ aH) aE)
  have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have haF : 0 < aF := lt_min (by positivity) (by positivity)
  let c := min (cW / (L : ℝ) ^ 2) cQ
  let aR := min (1 / (320 * (L : ℝ))) (c / (30 * (L : ℝ) ^ 3))
  have hc : 0 < c := lt_min (by positivity) hcQ
  have haR : 0 < aR := lt_min (by positivity) (by positivity)
  refine ⟨w, min a aR, lt_min (lt_min haF (lt_min (lt_min haC haH) haE)) haR, ?_⟩
  intro S hSL hw hR₂₁ hT ΩD hGrid hWide U hU α hα hReg hSmall
  have hsmall := hSmall.trans (min_le_left a aR)
  have hsmallR := hSmall.trans (min_le_right a aR)
  let e := S.mM - 1
  have hm₅ : m + 5 ≤ S.mM := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have he₀ : e₀ + 1 ≤ S.mM := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have hw' : max wC wH ≤ S.mM := (le_max_right _ _).trans hw
  have hme : m + 1 ≤ e := by dsimp only [e]; omega
  have heM : e + 1 ≤ S.mM := by dsimp only [e]; omega
  have he : 2 ≤ e := by dsimp only [e]; omega
  have hm₂ : 2 ≤ S.mM := by omega
  have hm₃ : 3 ≤ S.mM := by omega
  have he₄ : 4 ≤ e - m := by dsimp only [e]; omega
  have h₃ : 27 ≤ S.L ^ 3 := Nat.pow_le_pow_left S.three_le_L 3
  have hM : 12 ≤ S.L ^ S.mM :=
    (by omega : 12 ≤ S.L ^ 3).trans (Nat.pow_le_pow_right S.Lpos hm₃)
  have hR : 12 * S.L ≤ S.R := by omega
  have hRe : 21 * L ≤ S.L ^ (e - m) := by
    rw [← hSL]
    calc
      _ ≤ S.L ^ 3 * S.L := Nat.mul_le_mul_right _ (by omega)
      _ = S.L ^ 4 := rfl
      _ ≤ _ := Nat.pow_le_pow_right S.Lpos he₄
  have hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right (S.L ^ S.mM) hR₂₁
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * S.L ≤ S.R * S.L ^ S.mM from
      (show 2 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)))
  let hD := hGrid hM hR
  have hn := hn_of_mM S hm₂
  let D := S.ef ⁻¹' ΩD
  have hSLp : (0 : ℝ) < S.L := Nat.cast_pos.mpr S.Lpos
  let ε := 30 * (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ S.mM * α
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hεc : ε ≤ c := by
    have hs := hsmallR.trans (min_le_right _ _)
    rw [← hSL] at hs
    have ht := (le_div_iff₀ (mul_pos (by norm_num : 0 < (30 : ℝ)) (pow_pos hSLp 3))).mp hs
    simpa only [ε, mul_comm _ (30 * (S.L : ℝ) ^ 3), mul_assoc] using ht
  have h320 : 320 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM * α ≤ 1 := by
    have hs := hsmallR.trans (min_le_left _ _)
    rw [← hSL] at hs
    have ht := (le_div_iff₀ (mul_pos (by norm_num : 0 < (320 : ℝ)) hSLp)).mp hs
    simpa only [mul_comm _ (320 * (S.L : ℝ)), mul_assoc] using ht
  have hPlaq := wide_scaled_plaquettes hWide hRM hα h320 hReg
  have hεW : ε * (S.L : ℝ) ^ 2 ≤ cW := by
    rw [hSL]
    exact (le_div_iff₀ (pow_pos hLp 2)).mp (hεc.trans (min_le_left _ _))
  have hS₀ : hS S = (L - 1) / 2 := by simp [hS, hSL]
  have hWG := hRealW S hS₀ hRM₂ hn U hU ε hε hεW D
    (fun y _ hy z hz => positive_average_region_retained hWide hRM₂ hy (S.toDomSeq.mem_sc y) z hz)
    hPlaq
  have hW := fun y hy x (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) =>
    G.unitary _ (hWG y hy x)
  have hRM₄ : 4 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 4 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hQ := hRealQ S hSL hRM₄ hn U hU hε (hεc.trans (min_le_right _ _)) D
    (rowBox_subset_wide hWide hRM₄) hPlaq
  let B₀ : Form1 N (SequenceAverages.N0 S) := 0
  have hBc (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (_ : x ∈ nearD S D) :
      B₀ i x ∈ G.lieC := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hB : RegCovFieldOn S (nearD S D) U B₀ 0 := by
    constructor <;> intros <;> simp [B₀, Ad]
  have hBU (i : Fin 4) (x : Site (SequenceAverages.N0 S)) (_ : x ∈ nearD S D) :
      U i x = expU (Complex.I • B₀ i x) * U i x := by simp [B₀]
  have hCanon (V : Config N (SequenceAverages.N0 S))
      (hV : V = fun i x => expU (Complex.I • truncD S D B₀ i x) * U i x) : V = U := by
    rw [hV]
    funext i x
    simp [truncD, B₀]
  have hsF : (S.L : ℝ) ^ S.mM * α + 0 ≤
      min ((1 / 32) / (20 * (S.L : ℝ) ^ 3)) (aP / (18 * (S.L : ℝ) ^ 2 * (20 * (S.L : ℝ) ^ 3))) := by
    rw [add_zero, hSL]
    exact (by rwa [← hSL] : (L : ℝ) ^ S.mM * α ≤ a).trans (min_le_left _ _)
  obtain ⟨VF, hVF, _, _, _, hβ, _, hβ₀, hβP, hFrames⟩ :=
    retained_vector_walk_frame_of_boundary G hGc hconn hM hR hT hRM hD hWide
      U hU hα le_rfl haP hReg B₀ hBc hB U hBU hsF
  have hLocal := hPos S hSL hM hR hme heM he
    (show mP ≤ m by dsimp only [m]; omega) hRe hD hWide U hU _
    hβ (by simpa using hβ₀) (by simpa using hβP)
  have hFrame : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U
        (20 * (S.L : ℝ) ^ (S.mM + 3) * α) 0 := by
    rw [hCanon VF hVF] at hFrames
    simpa using hFrames
  have hLoc := fun q hq => hLocal q hq (hFrame q hq)
  have aC' : (S.L : ℝ) ^ S.mM * α + 0 ≤ aC₀ := by
    rw [add_zero]
    exact hsmall.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have aH' : (S.L : ℝ) ^ S.mM * α + 0 ≤ aH := by
    rw [add_zero]
    exact hsmall.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have aE' : (S.L : ℝ) ^ S.mM * α + 0 ≤ aE := by
    rw [add_zero]
    exact hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨VC, hVC, _, _, hKG, _, _, _, _, _, hUnits⟩ := hC S hSL hM hR hme heM hT he
    (show mC ≤ m by dsimp only [m]; omega) (show eC ≤ e by dsimp only [e₀, e] at *; omega)
    (show wC ≤ S.mM by omega) hRe hn hRM hD hWide U α hα hU hReg B₀ hBc 0 le_rfl hB U hBU aC'
  rw [hCanon VC hVC] at hKG hUnits
  obtain ⟨VH, hVH, _, _, _, hContract⟩ := hHalf S hSL hM hR hme heM hT he
    (show mH ≤ m by dsimp only [m]; omega) (show eH ≤ e by dsimp only [e₀, e] at *; omega)
    (show wH ≤ S.mM by omega) hRe hn hRM hD hWide U α hα hU hReg B₀ hBc 0 le_rfl hB U hBU aH'
  rw [hCanon VH hVH] at hContract
  obtain ⟨VE, hVE, _, _, _, hElliptic⟩ := hEl S hSL hM hR hme heM hT he
    (show mE ≤ m by dsimp only [m]; omega) hRe hRM hD hWide U α hα hU hReg B₀ hBc 0 le_rfl hB U hBU aE'
  rw [hCanon VE hVE] at hElliptic
  have hKq (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)) := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let Dq := scalarCubeDir hM hR hme heM hD q
    have heq : vectorCubeOp hM hR hme heM hD hG U q =
        DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dq
          (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne') := by
      unfold vectorCubeOp
      exact dite_eq_left hq
    rw [heq]
    exact (hElliptic q hq).2.2.1
  have hRMq (q) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    have hL' : T.L = L := hSL
    have hR' : T.R = S.L ^ (e - m) := rfl
    have h₂ : 2 * T.L ≤ T.R := by omega
    exact_mod_cast h₂.trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
  obtain ⟨hKD, hMD⟩ := hUnits
  have hUG : U.IsGaugeField := fun i z => G.unitary _ (hU i z)
  exact ⟨hKD, hMD, hKG,
    fun f g => ⟨SequenceSymmetry.DeltaP_symm S d f g, SequenceSymmetry.Gp_symm S hG d hKD f g⟩,
    SequenceSymmetry.Mop_symm S hG d hKD,
    fun f g hf hg => ⟨DAD_symm S hG d hKD hMD f g hf hg, GsD_symm S hG d hKD hMD hKG f g⟩,
    retained_scalar_real_positive hG U D hUG hW hKD,
    retained_scalar_block_real_positive hG U D hUG hW hKD hMD,
    retained_vector_positive_of_walk hG hM hR hme heM hD hGc U hU hm₂ hRM₂ hn hRMq hKq
      hLoc hW hQ hKD hMD hKG hContract⟩

/-- For a real wide gauge field, the checked walk contraction and the
positive local inverses give a positive torus vector operator. -/
theorem torus_vector_positive_of_wide_gauge (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ mW : ℕ, ∃ aW : ℝ, 0 < aW ∧
      ∀ S : SeqDom, S.L = L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
          ∀ α : ℝ, 0 ≤ α → S.toDomSeq.RegWide G S.mM U α Set.univ →
          (S.L : ℝ) ^ S.mM * α ≤ aW →
          (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
            (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
          (∀ f : Form1 N (SequenceAverages.N0 S), (∀ i z, f i z ∈ G.lie) →
            ∀ c, Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U f c ∈ G.lie) →
          let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Set.univ⟩
          let Δ := DeltaAD S hG d.inN d.log U 1 d.ΩD (aC_ne S)
          UnitG' S hG d ∧
            ∀ f : Form1 N (SequenceAverages.N0 S), (∀ i z, f i z ∈ G.lie) →
              f ≠ 0 → 0 < (pairForm1 (aC S) (Δ f) f).re := by
  obtain ⟨mW, aW, haW, hPos⟩ := retained_propagators_positive_of_wide_gauge G hGc hG hconn L hL
  refine ⟨mW, aW, haW, ?_⟩
  intro S hSL hw hR₂₁ hT U hU α hα hreg hsmall _ _
  have hWide : WideDom S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) :=
    fun _ _ _ _ => Set.mem_univ _
  have hReg : S.toDomSeq.RegWide G S.mM U α (dirichletRegularSites S Set.univ) := by
    intro j hj c s hs _
    exact hreg j hj c s hs (fun _ _ => Set.mem_univ _)
  obtain ⟨hK, _, _, _, _, _, _, _, h⟩ := hPos S hSL hw hR₂₁ hT Set.univ (fun _ _ => Or.inl rfl)
    hWide U hU α hα hReg hsmall
  exact ⟨hK, fun f hf hf0 =>
    (h f (piF1_lie S hG (fun i z => GaugeGroup.lie_subset_lieC (hf i z))) hf hf0).2⟩

end CoreLean.BlockFormDirichlet

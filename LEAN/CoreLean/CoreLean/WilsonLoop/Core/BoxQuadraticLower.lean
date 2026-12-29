module

public import CoreLean.WilsonLoop.Core.BoxLayerRelation
public import CoreLean.WilsonLoop.Core.BoxLayerCard
public import CoreLean.WilsonLoop.Core.FirstOrderEnergy

/-!
# The lower bound of the quadratic form of the box

The quadratic term of the expansion of the action of the last stage controls the field `B'` on the bonds of `𝐁₀` outside the innermost layers (Core, `lem:box-shells-action` and the proof of
`lem:box-test-action`).

* `Label.IsSmallOld.exists_sq_norm_boxField_le`: the bound.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SequenceIndex AxialReference LatticePaths LatticePath RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

/-- The weighted form `Σ_p ζ(p)|a₀²(D_{U₀}K)(p)|²` of the first-order move `K` for `B'`. -/
def boxForm {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (hG : G.LieInput) (V₀ : Data G C.toScales) (U₀ : GField G C.size) (r B₆ : ℝ) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) : ℝ :=
  ∑ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ℓ.boxShellActionWeight P.toOperationParams X p * (C.spacing 0 ^ 2 *
    hs (D1 ((C.spacing 0 : ℝ) : ℂ) U₀.toConfig ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv hG (ℓ.componentSupport X) V₀ U₀ r B₆ (hX.boxFieldRows hL 𝔫 B')) p.2.1 p.2.2 p.1)) ^ 2

/-- **The lower bound of the quadratic form of the box** (Core, `lem:box-shells-action`, and the proof of `lem:box-test-action`): there are `ε₀ > 0` and `C₀`, depending on `L` and `G` only, with the
following property. Let `(V₀, U₀)` be a base for the last sequence on the support of a small and old component, with plaquettes of at most `α(a₀/a_j)²` in the layers, `L²α ≤ ε₀`, within
`ε L^{-n}` and `ε ≤ ε₀` of `1` next to the box and outside the box `Q_q` of a layer `q > h`, and let the boxes of the layers have at most `K` points on a side. Let `B'` have values in `𝔤` on `𝐁₀` and vanish on `T^r_0`. Then
`‖B'(b)‖² ≤ C₀K⁴(Σ_p ζ(p)|a₀²(D_{U₀}K)(p)|² + K⁴((1 + B₆)ε‖B'‖)²)` for every bond `b` of `𝐁₀` of a layer above `q` which has no end in `Q_{q+1}`.
Nothing is asked of the base in `Q_q`, where near the old region it is not close to `1`. -/
theorem exists_sq_norm_boxField_le (hG : G.LieInput) (hGc : IsClosed G.mats) {L : ℕ} (hL3 : 3 ≤ L) :
    ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C₀ ∧ ∀ (C : CubeSystem), C.L = L → ∀ (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
      (hX : ℓ.IsSmallOld P.toOperationParams X), (hX.stageLocalSeq hL 𝔫 P.depth).toSeqDom.IsWide (C.toTorus (ℓ.componentSupport X)) →
      ∀ (V₀ : Data G C.toScales) (U₀ : GField G C.size) (a₀v r B₆ : ℝ), (hX.stageLocalSeq hL 𝔫 P.depth).IsSupportBackgroundBase hG (ℓ.componentSupport X) a₀v V₀ U₀ r B₆ → 0 < r → 0 ≤ B₆ →
      ∀ α : ℝ, 0 ≤ α → (C.L : ℝ) ^ 2 * α ≤ ε₀ →
      (∀ j ≤ C.k, ∀ p ∈ plaquettesIn (ℓ.componentSupport X ∩ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j), (plaqDev U₀ p : ℝ) ≤ α * (C.spacing 0 / C.spacing j) ^ 2) →
      ∀ q : ℕ, P.oldOrder n < q → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ →
      (∀ μ, ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n), x + unit _ μ ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) → x ∉ ℓ.boxQ P.toOperationParams X q → x + unit _ μ ∉ ℓ.boxQ P.toOperationParams X q → ‖((U₀ μ x : GLN) : Mat) - 1‖ ≤ ε * ((C.L : ℝ) ^ n)⁻¹) →
      (∀ i (hi : i ≤ C.k), i ≤ n → ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, (C.cells i hi).centre b.2 ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) →
        (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) → (C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X q → (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X q → ‖((V₀ i b.1 b.2 : GLN) : Mat) - 1‖ ≤ ε) →
      ∀ (R : SignedPerm (Fin 4)) (K : ℕ), 1 ≤ K →
      (∀ i (hi : i ≤ C.k), P.oldOrder n ≤ i → i ≤ n →
        SidesLE K ((C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i)).site)) →
      ∀ B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat, (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi, B' i b = 0) →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, q < i →
      (C.cells i hi).centre b.2 ∉ ℓ.boxQ P.toOperationParams X (q + 1) → (C.cells i hi).centre (b.2 + unit _ b.1) ∉ ℓ.boxQ P.toOperationParams X (q + 1) →
      ‖B' i b‖ ^ 2 ≤ C₀ * K ^ 4 * (hX.boxForm hL 𝔫 hG V₀ U₀ r B₆ B' + K ^ 4 * ((1 + B₆) * ε * ‖hX.boxFieldRows hL 𝔫 B'‖) ^ 2) := by
  classical
  obtain ⟨ε₀, C₁, hε₀, hC₁, Hrel⟩ := exists_norm_boxAverages_sub_le (N := N) hG hGc hL3
  refine ⟨ε₀, 80000 * L ^ 3 * (2 * N + 512 * 257 * L ^ 2) + 11000000 * L ^ 2 * C₁ ^ 2, hε₀, by positivity, ?_⟩
  intro C hCL hL 𝔫 n ℓ P X hX hWide V₀ U₀ a₀v r B₆ hbase hr hB₆ α hα hαε hP q hhq ε h0 hε hU hV R K hK1 hK B' hB hB0 i hi b hb hqi hbQ₁ hbQ₂
  have hih : P.oldOrder n < i := hhq.trans hqi
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖hX.boxFieldRows hL 𝔫 B'‖ := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := hβ ▸ norm_nonneg _
  obtain ⟨F, hF⟩ : ∃ F, F = hX.boxForm hL 𝔫 hG V₀ U₀ r B₆ B' := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by
    rw [hF]; exact sum_nonneg fun p _ => mul_nonneg boxShellActionWeight_mem_Icc.1 (sq_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : Fin 4 × Site C.size → Mat, A = fun q => ((C.spacing 0 : ℝ) : ℂ) • (hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv hG (ℓ.componentSupport X) V₀ U₀ r B₆ (hX.boxFieldRows hL 𝔫 B') q.1 q.2 := ⟨_, rfl⟩
  have hLn : 0 < C.L ^ n := pow_pos C.L_pos n
  have hMR : 1 ≤ C.M * C.R n := by
    have h1 : 0 < (C.r n ℓ.ord_le).side := (C.r n ℓ.ord_le).side_pos
    rw [C.r_side] at h1
    exact Nat.pos_of_mul_pos_right h1
  have h7 : ∀ {m : ℕ}, m ≤ 7 → m * C.L ^ n ≤ 7 * (C.M * C.R n * C.L ^ n) := fun hm => Nat.mul_le_mul hm (Nat.le_mul_of_pos_left _ hMR)
  have H : C.toScales.IsLayerBoxes (P.oldOrder n) n (ℓ.boxQ P.toOperationParams X) := hX.isLayerBoxes_boxShell hL
  -- the boxes are far from each other
  have hsep : ∀ j, P.oldOrder n < j → j + 1 ≤ n → DistGE (4 * C.L ^ (j + 1)) (ℓ.boxQ P.toOperationParams X j) (ℓ.boxQ P.toOperationParams X (j + 1))ᶜ := by
    intro j hjh hj
    have h := hX.distGE_reducedRegion_succ hL hjh (by omega)
    rw [← boxShell_succ_sub_eq_reducedRegion hjh (by omega), ← boxShell_succ_sub_eq_reducedRegion (by omega) hj] at h
    refine h.mono ?_ Subset.rfl Subset.rfl
    have h1 : C.L ^ 2 ≤ C.M := Nat.pow_le_pow_right C.L_pos (by have := C.eM₂_add_two_le; omega)
    have h2 : C.L ≤ C.M := (Nat.le_self_pow (by norm_num) _).trans h1
    rw [pow_succ']
    have h3 := Nat.mul_le_mul_right (C.L ^ j) h2
    have h4 : 27 * C.M * C.L ^ j = 27 * (C.M * C.L ^ j) := by ring
    rw [h4]; omega
  -- the averages on the layers above `q`
  have hrel : ∀ j (hj : j ≤ C.k), q < j → j ≤ n → ∀ c : Fin 4 × Site (C.cellNum j),
      (C.cells j hj).centre c.2 ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) → (C.cells j hj).centre (c.2 + unit _ c.1) ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) →
      ((C.cells j hj).centre c.2 ∉ ℓ.boxQ P.toOperationParams X j ∨ (C.cells j hj).centre (c.2 + unit _ c.1) ∉ ℓ.boxQ P.toOperationParams X j) →
      (j = n ∨ ((C.cells j hj).centre c.2 ∈ ℓ.boxQ P.toOperationParams X (j + 1) ∧ (C.cells j hj).centre (c.2 + unit _ c.1) ∈ ℓ.boxQ P.toOperationParams X (j + 1))) →
      (C.cells j hj).centre c.2 ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n) → (C.cells j hj).centre (c.2 + unit _ c.1) ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n) →
      ‖((C.L : ℝ) ^ j • C.toScales.levelAverage Mat j (hj.trans (Nat.le_add_left _ _)) A) c - (hX.boxFieldExt hL B' j c -
          (hX.stageLocalSeq hL 𝔫 P.depth).outerMean (hX.boxFieldExt hL B') j hj c.2 + (hX.stageLocalSeq hL 𝔫 P.depth).outerMean (hX.boxFieldExt hL B') j hj (c.2 + unit _ c.1))‖ ≤
        C₁ * (1 + B₆) * ε * β := by
    intro j hj hqj h2 c hc₁ hc₂ hQ hQ' hQ₁ hQ₂
    have h1 : P.oldOrder n < j := hhq.trans hqj
    have hd : dinf ((C.cells j hj).centre c.2) ((C.cells j hj).centre (c.2 + unit _ c.1)) ≤ C.L ^ j := (C.cells j hj).dinf_centre_add_unit_le c.2 c.1
    -- the sites near the ends are not in the box of the layer `q`
    have hfar : ∀ y, dinf ((C.cells j hj).centre c.2) y ≤ 2 * C.L ^ j ∨ dinf ((C.cells j hj).centre (c.2 + unit _ c.1)) y ≤ 2 * C.L ^ j → y ∉ ℓ.boxQ P.toOperationParams X q := by
      intro y hy hyQ
      obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
      have hs := hsep l (by omega) h2
      have hy' := hX.boxQ_mono (by omega : q ≤ l) hyQ
      have hL0 : 0 < C.L ^ (l + 1) := pow_pos C.L_pos _
      have aux : ∀ a b : Site C.size, dinf a b ≤ C.L ^ (l + 1) → dinf a y ≤ 2 * C.L ^ (l + 1) ∨ dinf b y ≤ 2 * C.L ^ (l + 1) →
          dinf y a ≤ 3 * C.L ^ (l + 1) ∧ dinf y b ≤ 3 * C.L ^ (l + 1) := by
        intro a b hab h
        have t₁ := dinf_triangle y b a
        have t₂ := dinf_triangle y a b
        rw [dinf_comm b a] at t₁
        rw [dinf_comm a y, dinf_comm b y] at h
        omega
      obtain ⟨h4, h5⟩ := aux _ _ hd hy
      rcases hQ with hQ | hQ
      · have h3 := hs y hy' _ (mem_compl.2 hQ)
        omega
      · have h3 := hs y hy' _ (mem_compl.2 hQ)
        omega
    have hint : ∀ {x : Site C.size}, x ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) → x ∈ ℓ.componentInterior X := fun hx => by
      obtain ⟨z, hz, hzx⟩ := mem_boxNbhd.1 hx
      exact hX.mem_componentInterior_of_dinf_le hz (hzx.trans (h7 (by norm_num)))
    have hΩ : ∀ {x : Site C.size}, x ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) → x ∉ ℓ.boxQ P.toOperationParams X j → x ∈ ℓ.reducedΩ P.toOperationParams X j := fun hx hxQ =>
      hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 _ (hX.mem_stageLocalSeq_Ω_of_mem_boxNbhd hL 𝔫 (h7 (by norm_num)) hx h1.le h2 hxQ)
    have hΩ' : ∀ {x : Site C.size}, (j = n ∨ x ∈ ℓ.boxQ P.toOperationParams X (j + 1)) → x ∉ ℓ.reducedΩ P.toOperationParams X (j + 1) := fun hx => by
      rcases hx with hx | hx
      · rw [reducedΩ_of_gt (by omega)]; simp
      · exact (hX.mem_boxQ_iff_notMem_reducedΩ (hX.boxQ_subset_treatedBox _ hx) (by omega) (by omega)).1 hx
    have hlay := hX.mem_layerBonds_of_ends hL 𝔫 (hi := hj) h2 (hint hc₁) (hint hc₂) (hQ.imp (hΩ hc₁) (hΩ hc₂)) (hΩ' (hQ'.imp id And.left)) (hΩ' (hQ'.imp id And.right))
    rw [hA, hβ]
    exact Hrel C hCL hL 𝔫 n ℓ P X hX hWide V₀ U₀ a₀v r B₆ hbase hr hB₆ α hα hαε hP _ ε h0 hε hU hV B' hB j hj h2 c hlay hc₁ hc₂ hQ₁ hQ₂ (fun y hy => hfar y (Or.inl hy)) (fun y hy => hfar y (Or.inr hy))
  -- the block means
  have hmean₀ : ∀ j (hj : j ≤ C.k), P.oldOrder n < j → j ≤ n → ∀ y : Site (C.cellNum j), (C.cells j hj).centre y ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) →
      (C.cells j hj).centre y ∉ ℓ.boxQ P.toOperationParams X j → (hX.stageLocalSeq hL 𝔫 P.depth).outerMean (hX.boxFieldExt hL B') j hj y = 0 := by
    intro j hj h1 h2 y hy hyQ
    rcases j with _ | j
    · rfl
    · exact ite_eq_left (hX.mem_stageLocalSeq_Ω_of_mem_boxNbhd hL 𝔫 (h7 (by norm_num)) hy h1.le h2 hyQ)
  have hmean₁ : ∀ j (hj : j + 1 ≤ C.k), P.oldOrder n ≤ j → j + 1 ≤ n → ∀ y : Site (C.cellNum (j + 1)), (C.cells (j + 1) hj).centre y ∈ ℓ.boxQ P.toOperationParams X (j + 1) →
      (hX.stageLocalSeq hL 𝔫 P.depth).outerMean (hX.boxFieldExt hL B') (j + 1) hj y = siteL (N := N) (blockMid hj y) C.blockRadius (fun σ z => hX.boxFieldExt hL B' j (σ, z)) := by
    intro j hj h1 h2 y hy
    have hyΩ : (C.cells (j + 1) hj).centre y ∉ (hX.stageLocalSeq hL 𝔫 P.depth).Ω (j + 1) := fun h =>
      (hX.mem_boxQ_iff_notMem_reducedΩ (hX.boxQ_subset_treatedBox _ hy) (by omega) (by omega)).1 hy (hX.stageLocalSeq_depth_Ω_subset_reducedΩ hL 𝔫 _ h)
    refine (ite_eq_right hyΩ).trans (congrArg _ ?_)
    funext σ z
    by_cases hz : (σ, z) ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds j ((Nat.le_succ j).trans hj)
    · exact ite_eq_left hz
    · refine (ite_eq_right hz).trans (Eq.symm (ite_eq_right fun ⟨h3, h4⟩ => hz ?_))
      exact (mem_inter.1 (hX.boxBonds_subset_stageDataBonds hL 𝔫 _ _ h4)).1
  -- the energies
  have hE1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 + B₆) * ε * β := ⟨_, rfl⟩
  have hen : ∀ (T : Finset (Site C.size)), T ⊆ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) → Disjoint T (ℓ.boxQ P.toOperationParams X q) → ∀ j, P.oldOrder n ≤ j → j ≤ n →
      Disjoint T (ℓ.boxQ P.toOperationParams X j) → ∀ m : ℕ, m ≤ n → m ≤ j + 1 → (#T : ℝ) ≤ 257 * K ^ 4 * ((C.L : ℝ) ^ m) ^ 4 →
      curvatureEnergyOn A (plaquettesIn T) ≤ (2 * N + 512 * 257 * C.L ^ 2) * (F + K ^ 4 * Y ^ 2) := by
    intro T hT hT₁ j h1 h2 hT₂ m hm hmj hcard
    have hrows : ∀ c, hX.boxFieldRows hL 𝔫 B' c ∈ G.lieC := fun c => by
      change hX.boxFieldExt hL B' _ _ ∈ _
      unfold boxFieldExt
      split_ifs with h
      · obtain ⟨h3, h4⟩ := h; exact G.lie_subset_lieC (hB _ h3 _ h4)
      · exact G.lie_subset_lieC G.zero_mem_lie
    have h3 := hbase.curvatureEnergyOn_supportBackgroundDeriv_le hr hB₆ hrows (P := plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) (ζ := ℓ.boxShellActionWeight P.toOperationParams X)
      (fun p _ => boxShellActionWeight_mem_Icc.1) (T := T) (fun p hp => hX.boxShellActionWeight_eq_one_of_boxNbhd (h7 (by norm_num)) hT (disjoint_left.2 fun x hx hx' => disjoint_left.1 hT₁ hx (hX.boxQ_mono hhq hx')) hp) (j := j)
      (fun x hx => hX.mem_stageLocalSeq_Ω_of_mem_boxNbhd hL 𝔫 (h7 (by norm_num)) (hT hx) h1 h2 (disjoint_left.1 hT₂ hx)) (τ := ε * ((C.L : ℝ) ^ n)⁻¹) (by positivity)
      (fun μ x hx hx' => hU μ x (hT hx) (hT hx') (disjoint_left.1 hT₁ hx) (disjoint_left.1 hT₁ hx'))
    rw [hA]
    refine h3.trans ?_
    rw [← hβ]
    have hFe : 2 * (N : ℝ) * F ≤ (2 * N + 512 * 257 * C.L ^ 2) * F := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hF0
    have hq : ((C.L : ℝ) ^ m) ^ 4 * ((((C.L : ℝ) ^ n)⁻¹) ^ 2 * (((C.L : ℝ) ^ j)⁻¹) ^ 2) ≤ C.L ^ 2 := by
      have q1 : (C.L : ℝ) ^ m * ((C.L : ℝ) ^ n)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact pow_le_pow_right₀ hE1 hm
      have q2 : (C.L : ℝ) ^ m * ((C.L : ℝ) ^ j)⁻¹ ≤ C.L := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_succ']; exact pow_le_pow_right₀ hE1 hmj
      calc _ = ((C.L : ℝ) ^ m * ((C.L : ℝ) ^ n)⁻¹) ^ 2 * ((C.L : ℝ) ^ m * ((C.L : ℝ) ^ j)⁻¹) ^ 2 := by ring
        _ ≤ 1 ^ 2 * (C.L : ℝ) ^ 2 := mul_le_mul (pow_le_pow_left₀ (by positivity) q1 2) (pow_le_pow_left₀ (by positivity) q2 2) (by positivity) (by positivity)
        _ = _ := by ring
    have hYB : (ε * (B₆ * β)) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by positivity) (by rw [hY]; have := mul_nonneg h0 hβ0; linarith only [this]) 2
    have he : 512 * (#T : ℝ) * (ε * ((C.L : ℝ) ^ n)⁻¹ * (B₆ * β) * ((C.L : ℝ) ^ j)⁻¹) ^ 2 ≤ 512 * 257 * C.L ^ 2 * (K ^ 4 * Y ^ 2) := by
      calc _ ≤ 512 * (257 * K ^ 4 * ((C.L : ℝ) ^ m) ^ 4) * (ε * ((C.L : ℝ) ^ n)⁻¹ * (B₆ * β) * ((C.L : ℝ) ^ j)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) (sq_nonneg _)
        _ = 512 * 257 * K ^ 4 * (((C.L : ℝ) ^ m) ^ 4 * ((((C.L : ℝ) ^ n)⁻¹) ^ 2 * (((C.L : ℝ) ^ j)⁻¹) ^ 2)) * (ε * (B₆ * β)) ^ 2 := by ring
        _ ≤ 512 * 257 * K ^ 4 * C.L ^ 2 * Y ^ 2 := mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity)) hYB (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hFe' : 0 ≤ 2 * (N : ℝ) * (K ^ 4 * Y ^ 2) := by positivity
    rw [hF] at hFe ⊢
    unfold boxForm at hFe ⊢
    linarith only [hFe, he, hFe']
  -- `B'` vanishes on the tree
  have htree : ∀ j (hj : j ≤ C.k), P.oldOrder n ≤ j → j ≤ n → ∀ c ∈ C.toScales.layerTree (P.oldOrder n) n (ℓ.boxQ P.toOperationParams X) (fun _ => LatticeSymm.ofSignedPerm R) j hj, hX.boxFieldExt hL B' j c = 0 := by
    intro j hj h1 h2 c hc
    unfold boxFieldExt
    split_ifs
    · exact hB0 j hj c (by rw [← layerTree_boxShell R hj h1 h2]; exact hc)
    · rfl
  have hBb : B' i b = hX.boxFieldExt hL B' i b := (ite_eq_left ⟨hi, hb⟩).symm
  rw [← hβ, ← hF, hBb]
  obtain ⟨hhi, hin, h3⟩ := hX.mem_boxBonds_cases hL hb
  -- the numbers
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hω : C₁ * (1 + B₆) * ε * β = C₁ * Y := by rw [hY]; ring
  rw [hω] at hrel
  have hC1 : (C₁ * Y) ^ 2 = C₁ ^ 2 * Y ^ 2 := mul_pow _ _ _
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = 2 * N + 512 * 257 * C.L ^ 2 := ⟨_, rfl⟩
  have hE₀0 : 0 ≤ E₀ := by rw [hE₀]; positivity
  rw [← hE₀] at hen
  have hFY : 0 ≤ E₀ * (F + K ^ 4 * Y ^ 2) := by positivity
  have hL3r : (1 : ℝ) ≤ (C.L : ℝ) ^ 3 := one_le_pow₀ hE1
  have hL2r : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ hE1
  have hK24 : (K : ℝ) ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK1r (by norm_num)
  rw [← hCL, ← hY, ← hE₀]
  have hfin : ∀ (E x y : ℝ), E ≤ E₀ * (F + K ^ 4 * Y ^ 2) → 0 ≤ x → x ≤ 80000 * C.L ^ 3 → y ≤ 11000000 * C.L ^ 2 →
      x * E + y * K ^ 4 * (C₁ * Y) ^ 2 ≤ (80000 * C.L ^ 3 * E₀ + 11000000 * C.L ^ 2 * C₁ ^ 2) * (F + K ^ 4 * Y ^ 2) := by
    intro E x y h1 h2 h3 h4
    have e1 : x * E ≤ 80000 * C.L ^ 3 * (E₀ * (F + K ^ 4 * Y ^ 2)) := (mul_le_mul_of_nonneg_left h1 h2).trans (mul_le_mul_of_nonneg_right h3 hFY)
    have e2 : y * (K ^ 4 * (C₁ ^ 2 * Y ^ 2)) ≤ 11000000 * C.L ^ 2 * (K ^ 4 * (C₁ ^ 2 * Y ^ 2)) := mul_le_mul_of_nonneg_right h4 (by positivity)
    have e3 : 0 ≤ 11000000 * (C.L : ℝ) ^ 2 * C₁ ^ 2 * F := by positivity
    rw [hC1]
    linarith only [e1, e2, e3]
  have hfin' : ∀ (B E x y : ℝ), E ≤ E₀ * (F + K ^ 4 * Y ^ 2) → 0 ≤ x → 0 ≤ y → 0 ≤ E → x ≤ 80000 * C.L ^ 3 → y ≤ 11000000 * C.L ^ 2 → B ≤ K ^ 2 * (x * E + y * K ^ 4 * (C₁ * Y) ^ 2) →
      B ≤ (80000 * C.L ^ 3 * E₀ + 11000000 * C.L ^ 2 * C₁ ^ 2) * K ^ 4 * (F + K ^ 4 * Y ^ 2) := by
    intro B E x y h1 h2 h2' h2'' h3 h4 h5
    refine h5.trans ((mul_le_mul_of_nonneg_right hK24 (by positivity)).trans ((mul_le_mul_of_nonneg_left (hfin E x y h1 h2 h3 h4) (by positivity)).trans (le_of_eq (by ring))))
  -- the sites of the boxes
  have hnb : ∀ {x : Site C.size} (j m : ℕ), x ∈ ℓ.boxQ P.toOperationParams X j → x ∈ ℓ.boxNbhd P.toOperationParams X m := fun j m hx => treatedBox_subset_boxNbhd (hX.boxQ_subset_treatedBox j hx)
  have hQh : ∀ {x : Site C.size} {j k : ℕ}, j ≤ k → x ∉ ℓ.boxQ P.toOperationParams X k → x ∉ ℓ.boxQ P.toOperationParams X j := fun hjk hx h => hx (hX.boxQ_mono hjk h)
  have hcardQ : ∀ j, P.oldOrder n ≤ j → j ≤ n → (#(ℓ.boxQ P.toOperationParams X (j + 1)) : ℝ) ≤ K ^ 4 * ((C.L : ℝ) ^ j) ^ 4 := fun j h1 h2 => by
    exact_mod_cast H.card_le R h1 h2 (h2.trans ℓ.ord_le) (hK j (h2.trans ℓ.ord_le) h1 h2)
  -- the shells above `q`
  have hshell : ∀ j (hj : j ≤ C.k), q < j → j ≤ n → ∀ c ∈ bondsIn (C.toScales.pointsAt j hj (ℓ.boxQ P.toOperationParams X (j + 1)) \ C.toScales.pointsAt j hj (ℓ.boxQ P.toOperationParams X j)),
      ‖((C.L : ℝ) ^ j • C.toScales.levelAverage Mat j (hj.trans (Nat.le_add_left _ _)) A) c - hX.boxFieldExt hL B' j c‖ ≤ C₁ * Y := by
    intro j hj hqj h2 c hc
    have h1 : P.oldOrder n < j := hhq.trans hqj
    obtain ⟨hc₁, hc₂⟩ := mem_bondsIn.1 hc
    obtain ⟨p₁, q₁⟩ := mem_sdiff.1 hc₁
    obtain ⟨p₂, q₂⟩ := mem_sdiff.1 hc₂
    rw [Scales.mem_pointsAt] at p₁ q₁ p₂ q₂
    have h := hrel j hj hqj h2 c (hnb _ _ p₁) (hnb _ _ p₂) (Or.inl q₁) (Or.inr ⟨p₁, p₂⟩) (hQh h1.le q₁) (hQh h1.le q₂)
    rwa [hmean₀ j hj h1 h2 _ (hnb _ _ p₁) q₁, hmean₀ j hj h1 h2 _ (hnb _ _ p₂) q₂, sub_zero, add_zero] at h
  rcases h3 with h3 | ⟨-, h3⟩ | ⟨he, h3⟩
  · -- a bond of the shell
    have h := H.sq_norm_shell_le_of_form R hhi hin hi (hK i hi hhi hin) (A := A) (B := hX.boxFieldExt hL B' i) (htree i hi hhi hin) (mul_nonneg hC₁ hY0) (hshell i hi hqi hin) h3
    refine hfin' _ _ 60 20000 (hen (ℓ.boxQ P.toOperationParams X (i + 1) \ ℓ.boxQ P.toOperationParams X i) (fun x hx => hnb _ _ (mem_sdiff.1 hx).1)
      (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (hX.boxQ_mono hqi.le hx')) i hhi hin (disjoint_left.2 fun x hx => (mem_sdiff.1 hx).2) i hin (Nat.le_succ i) ?_)
      (by norm_num) (by norm_num) (curvatureEnergyOn_nonneg _ _) (by linarith only [hL3r]) (by linarith only [hL2r]) h
    have h1 : (#(ℓ.boxQ P.toOperationParams X (i + 1) \ ℓ.boxQ P.toOperationParams X i) : ℝ) ≤ #(ℓ.boxQ P.toOperationParams X (i + 1)) := by exact_mod_cast card_le_card sdiff_subset
    have h2 : (0 : ℝ) ≤ K ^ 4 * ((C.L : ℝ) ^ i) ^ 4 := by positivity
    linarith only [h1, hcardQ i hhi hin, h2]
  · -- a bond which enters the next box
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hqj : q < j := by
      by_contra hlt
      have e : j = q := by omega
      rcases h3 with h3 | h3
      · exact hbQ₂ (by rw [← e]; exact Scales.mem_pointsAt.1 h3.2)
      · exact hbQ₁ (by rw [← e]; exact Scales.mem_pointsAt.1 h3.1)
    have hjh : P.oldOrder n < j := hhq.trans hqj
    have hsep : DistGE (2 * C.L ^ (j + 1)) (ℓ.boxQ P.toOperationParams X j) (ℓ.boxQ P.toOperationParams X (j + 1))ᶜ :=
      (hsep j hjh hin).mono (Nat.mul_le_mul_right _ (by norm_num)) Subset.rfl Subset.rfl
    have hj' : j ≤ C.k := (Nat.le_succ j).trans hi
    have hbm : ∀ y : Site (C.cellNum (j + 1)), y ∈ C.toScales.pointsAt (j + 1) hi (ℓ.boxQ P.toOperationParams X (j + 1 + 1)) →
        (hX.stageLocalSeq hL 𝔫 P.depth).outerMean (hX.boxFieldExt hL B') (j + 1) hi y =
          blockMeanSum C.toScales hi (C.toScales.pointsAt (j + 1) hi (ℓ.boxQ P.toOperationParams X (j + 1))) (hX.boxFieldExt hL B' j) y := fun y hy => by
      by_cases hyQ : y ∈ C.toScales.pointsAt (j + 1) hi (ℓ.boxQ P.toOperationParams X (j + 1))
      · exact (hmean₁ j hi hjh.le hin y (Scales.mem_pointsAt.1 hyQ)).trans (ite_eq_left hyQ).symm
      · exact (hmean₀ (j + 1) hi hih hin y (hnb _ _ (Scales.mem_pointsAt.1 hy)) fun h => hyQ (Scales.mem_pointsAt.2 h)).trans (ite_eq_right hyQ).symm
    have h := H.sq_norm_crossing_le_of_form R hK1 hjh.le hin hi hsep (C.toScales.three_le_cellNum_succ hi) (hK (j + 1) hi hhi hin) (hK j hj' hjh.le (by omega)) (A := A)
      (B := hX.boxFieldExt hL B' (j + 1)) (B' := hX.boxFieldExt hL B' j) (htree (j + 1) hi hhi hin) (htree j hj' hjh.le (by omega)) (mul_nonneg hC₁ hY0) ?_ (hshell j hj' hqj (by omega)) h3
    · refine hfin' _ _ (80000 * C.L ^ 3) (3010000 * C.L ^ 2) (hen (ℓ.boxQ P.toOperationParams X (j + 2) \ ℓ.boxQ P.toOperationParams X j) (fun x hx => hnb _ _ (mem_sdiff.1 hx).1)
        (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (hX.boxQ_mono hqj.le hx')) j hjh.le (by omega) (disjoint_left.2 fun x hx => (mem_sdiff.1 hx).2) (j + 1) hin le_rfl ?_)
        (by positivity) (by positivity) (curvatureEnergyOn_nonneg _ _) le_rfl (by linarith only [hL2r]) h
      have h1 : (#(ℓ.boxQ P.toOperationParams X (j + 2) \ ℓ.boxQ P.toOperationParams X j) : ℝ) ≤ #(ℓ.boxQ P.toOperationParams X (j + 2)) := by exact_mod_cast card_le_card sdiff_subset
      have h2 : (0 : ℝ) ≤ K ^ 4 * ((C.L : ℝ) ^ (j + 1)) ^ 4 := by positivity
      linarith only [h1, hcardQ (j + 1) hhi hin, h2]
    · intro c hc hc'
      obtain ⟨hc₁, hc₂⟩ := mem_bondsIn.1 hc
      have p₁ := Scales.mem_pointsAt.1 hc₁
      have p₂ := Scales.mem_pointsAt.1 hc₂
      rw [← hbm _ hc₁, ← hbm _ hc₂]
      have hcase : (C.cells (j + 1) hi).centre c.2 ∉ ℓ.boxQ P.toOperationParams X (j + 1) ∨ (C.cells (j + 1) hi).centre (c.2 + unit _ c.1) ∉ ℓ.boxQ P.toOperationParams X (j + 1) := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        exact hc' (mem_bondsIn.2 ⟨Scales.mem_pointsAt.2 hcon.1, Scales.mem_pointsAt.2 hcon.2⟩)
      have hd : dinf ((C.cells (j + 1) hi).centre c.2) ((C.cells (j + 1) hi).centre (c.2 + unit _ c.1)) ≤ C.L ^ (j + 1) := (C.cells (j + 1) hi).dinf_centre_add_unit_le c.2 c.1
      have hL0 : 0 < C.L ^ (j + 1) := pow_pos C.L_pos _
      have hQj : (C.cells (j + 1) hi).centre c.2 ∉ ℓ.boxQ P.toOperationParams X j ∧ (C.cells (j + 1) hi).centre (c.2 + unit _ c.1) ∉ ℓ.boxQ P.toOperationParams X j := by
        rcases hcase with h1 | h1
        · refine ⟨hQh (Nat.le_succ j) h1, fun h2 => ?_⟩
          have h3 := hsep _ h2 _ (mem_compl.2 h1)
          rw [dinf_comm] at h3
          omega
        · refine ⟨fun h2 => ?_, hQh (Nat.le_succ j) h1⟩
          have h3 := hsep _ h2 _ (mem_compl.2 h1)
          omega
      exact hrel (j + 1) hi hqi hin c (hnb _ _ p₁) (hnb _ _ p₂) hcase (Or.inr ⟨p₁, p₂⟩) (hQh hjh.le hQj.1) (hQh hjh.le hQj.2)
  · -- a bond which leaves the box
    subst i
    obtain ⟨Sf, hSf⟩ : ∃ Sf, Sf = surfaceNbhd (C.toScales.pointsAt n H.le_k (ℓ.boxQ P.toOperationParams X (n + 1))) := ⟨_, rfl⟩
    have hsurf : ∀ y ∈ Sf, (∃ z ∈ ℓ.treatedBox P.toOperationParams X, dinf z ((C.cells n hi).centre y) ≤ C.L ^ n) ∧ (C.cells n hi).centre y ∉ ℓ.boxQ P.toOperationParams X n := fun y hy => by
      rw [hSf] at hy
      refine ⟨?_, fun h => H.notMem_inner_of_mem_surfaceNbhd hy (Scales.mem_pointsAt.2 h)⟩
      obtain ⟨⟨y', hy', h1⟩, -⟩ := mem_surfaceNbhd.1 hy
      refine ⟨_, hX.boxQ_subset_treatedBox _ (Scales.mem_pointsAt.1 hy'), ?_⟩
      have h2 := C.toScales.dinf_centre_cells hi y' y
      rw [h2]
      exact (Nat.mul_le_mul_left _ h1).trans (le_of_eq (mul_one _))
    have hblock : ∀ x : Site C.size, (C.cells n hi).cubeOf x ∈ Sf → x ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X n := fun x hx => by
      obtain ⟨⟨z, hz, h1⟩, h2⟩ := hsurf _ hx
      refine ⟨mem_boxNbhd.2 ⟨z, hz, ?_⟩, fun h => h2 (H.isUnion_inner n H.le le_rfl hi x h (CubeGrid.centre_mem_sites _))⟩
      have h3 : dinf ((C.cells n hi).centre ((C.cells n hi).cubeOf x)) x ≤ (0 + 1) * (C.cells n hi).side := by
        refine CubeGrid.dinf_le_of_near ?_
        have e := CubeGrid.cubeOf_centre (g := C.cells n hi) ((C.cells n hi).cubeOf x)
        exact (congrArg (fun c => Cubes.Near 0 c ((C.cells n hi).cubeOf x)) e).mpr (Cubes.near_refl _ _)
      have h4 : (C.cells n hi).side = C.L ^ n := rfl
      rw [h4] at h3
      have h5 := dinf_triangle z ((C.cells n hi).centre ((C.cells n hi).cubeOf x)) x
      omega
    obtain ⟨W, hW⟩ : ∃ W, W = (ℓ.boxQ P.toOperationParams X (n + 1) \ ℓ.boxQ P.toOperationParams X n) ∪ (C.cells n hi).unionSites Sf := ⟨_, rfl⟩
    have hWm : ∀ x ∈ W, x ∈ ℓ.boxNbhd P.toOperationParams X (4 * C.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X n := fun x hx => by
      rw [hW] at hx
      rcases mem_union.1 hx with h | h
      · exact ⟨hnb _ _ (mem_sdiff.1 h).1, (mem_sdiff.1 h).2⟩
      · exact hblock x (CubeGrid.mem_unionSites.1 h)
    have hWc : (#W : ℝ) ≤ 257 * K ^ 4 * ((C.L : ℝ) ^ n) ^ 4 := by
      have h1 : (#W : ℝ) ≤ #(ℓ.boxQ P.toOperationParams X (n + 1)) + #Sf * ((C.L : ℝ) ^ n) ^ 4 := by
        have h2 : #W ≤ #(ℓ.boxQ P.toOperationParams X (n + 1)) + #Sf * (C.L ^ n) ^ 4 := by
          rw [hW]
          exact (card_union_le _ _).trans (add_le_add (card_le_card sdiff_subset) (le_of_eq ((C.cells n hi).card_unionSites _)))
        exact_mod_cast h2
      have h3 : (#Sf : ℝ) ≤ 256 * K ^ 4 := by
        rw [hSf]
        refine (card_surfaceNbhd_le _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact_mod_cast H.card_pointsAt_le R H.le le_rfl hi (hK n hi H.le le_rfl)
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ ((C.L : ℝ) ^ n) ^ 4)
      linarith only [h1, hcardQ n H.le le_rfl, h4]
    have hE := hen W (fun x hx => (hWm x hx).1) (disjoint_left.2 fun x hx hx' => (hWm x hx).2 (hX.boxQ_mono hqi.le hx')) n H.le le_rfl (disjoint_left.2 fun x hx => (hWm x hx).2) n le_rfl (Nat.le_succ n) hWc
    have h := H.sq_norm_outward_le_of_form R hK1 (hK n hi H.le le_rfl) (A := A) (B := hX.boxFieldExt hL B' n) (htree n hi H.le le_rfl) (mul_nonneg hC₁ hY0) ?_ ?_ (W := W)
      (by rw [hW]; exact subset_union_left) (fun x hx => by rw [hW]; exact mem_union_right _ (CubeGrid.mem_unionSites.2 (by rw [hSf]; exact hx))) (b := b) ?_
    · exact h.trans ((mul_le_mul_of_nonneg_left (hfin _ 4500 11000000 hE (by norm_num) (by linarith only [hL3r]) (by linarith only [hL2r])) (by positivity)).trans (le_of_eq (by ring)))
    · intro c hc
      rcases mem_union.1 hc with hc | hc
      · exact hshell n hi hqi le_rfl c hc
      · rw [← hSf] at hc
        obtain ⟨hc₁, hc₂⟩ := mem_bondsIn.1 hc
        have hnb' : ∀ y ∈ Sf, (C.cells n hi).centre y ∈ ℓ.boxNbhd P.toOperationParams X (2 * C.L ^ n) := fun y hy => by
          obtain ⟨⟨z, hz, h1⟩, -⟩ := hsurf y hy
          exact mem_boxNbhd.2 ⟨z, hz, h1.trans (Nat.le_mul_of_pos_left _ (by norm_num))⟩
        have q₁ := (hsurf _ hc₁).2
        have q₂ := (hsurf _ hc₂).2
        have h := hrel n hi hqi le_rfl c (hnb' _ hc₁) (hnb' _ hc₂) (Or.inl q₁) (Or.inl rfl) (hQh H.le q₁) (hQh H.le q₂)
        rwa [hmean₀ n hi hih le_rfl _ (hnb' _ hc₁) q₁, hmean₀ n hi hih le_rfl _ (hnb' _ hc₂) q₂, sub_zero, add_zero] at h
    · intro c _ hc₁ hc₂
      refine ite_eq_right fun ⟨h1, h2⟩ => ?_
      rw [Scales.mem_pointsAt] at hc₁ hc₂
      rw [boxQ_top] at hc₁ hc₂
      rcases Scales.mem_bondsMeeting.1 ((hX.mem_boxBonds hL).1 h2).2.1 with h3 | h3
      · exact hc₁ (mem_sdiff.1 h3).1
      · exact hc₂ (mem_sdiff.1 h3).1
    · simp only [Scales.mem_pointsAt]
      rw [boxQ_top]
      exact h3

end Label.IsSmallOld

end CoreLean.WilsonLoop

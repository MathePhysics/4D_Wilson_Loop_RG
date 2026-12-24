module

public import CoreLean.UnitFormCov
public import CoreLean.UnitMapsProof
public import CoreLean.WalkBlockInterp

@[expose] public section

/-! # `lem:unit-form-walks`, (UF4e): the bounds of the unit maps at the small pairs

BALABAN_CORE.tex, proof of `lem:unit-form-walks`, "Terms of one cube": the value of `hLQ̃ν` at `b₀(c)` is
`(Lq_c)^{-1}L(Q̃ν)(c)`, of a norm of at most `2L³C_um` times the largest norm of `ν` on `B¹(c)`, and
`‖B̃(y, x)B‖ ≤ C_um‖B‖_c` (`lem:unit-maps`(i), (ii)). Here, at a configuration small on `Q`:

* `eight_h_le_nn`: the lattices of the levels `j < k` have at least `8h + 8` sites per direction;
* `norm_le_of_ntr_le`: `|ntr(ZW)| ≤ K‖Z‖` for all `Z` gives `‖W‖ ≤ NK`;
* `le_of_small_normC`: a linear map reading `B¹(c)` only, bounded by `K‖B‖_c` for `‖B‖_c < r`, is bounded by `K‖B‖_c`;
* `unit_bounds_small`: `‖(Lq_c)⁻¹‖ ≤ 2L³`, `‖LQ̃B‖ ≤ C_um‖B‖_c` and `‖B̃(c₋, x)B‖ ≤ C_um‖B‖_c` at `Mⁿ(𝐔)`, at the bonds
  whose box lies in `Q` (`unitMaps` at the frame `W` of `ulf_decomp` and the exponent `X₀`). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `8h + 8 ≤ n_j = 2L^{m + k - j}` for `j < k`. -/
lemma eight_h_le_nn {h m k j : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) : 8 * h + 8 ≤ nn h m k j := by
  unfold nn
  have h1 : (2 * h + 1) ^ 2 ≤ (2 * h + 1) ^ (m + (k - j)) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-- **The norm of a matrix from its pairings**: `|ntr(ZW)| ≤ K‖Z‖` for all `Z` gives `‖W‖ ≤ NK` (`Z = W^*`:
`hs(W)² ≤ K‖W‖ ≤ K√N hs(W)`, `‖W‖ ≤ √N hs(W)`). -/
lemma norm_le_of_ntr_le [NeZero N] {W : Mat} {K : ℝ} (hK : 0 ≤ K) (hW : ∀ Z : Mat, ‖ntr (Z * W)‖ ≤ K * ‖Z‖) :
    ‖W‖ ≤ N * K := by
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : hs2 W ≤ K * ‖W‖ := by
    have e : hs2 W = ‖((hs2 W : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs2_nonneg W)]
    rw [e, ← BlockInterp.ntr_conj_mul_self]
    have := hW (Matrix.conjTranspose W)
    rwa [Matrix.l2_opNorm_conjTranspose] at this
  have h3 : ‖W‖ ≤ Real.sqrt N * hs W := opNorm_le_sqrt_mul_hs W
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have h4 : hs W ≤ K * Real.sqrt N := by
    by_cases h0 : hs W = 0
    · rw [h0]; positivity
    · have hpos : 0 < hs W := lt_of_le_of_ne (hs_nonneg W) (Ne.symm h0)
      have h5 : hs W ^ 2 ≤ K * Real.sqrt N * hs W := by
        rw [hs_sq]
        calc hs2 W ≤ K * ‖W‖ := h1
          _ ≤ K * (Real.sqrt N * hs W) := mul_le_mul_of_nonneg_left h3 hK
          _ = _ := by ring
      nlinarith
  have hNN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc ‖W‖ ≤ Real.sqrt N * hs W := h3
    _ ≤ Real.sqrt N * (K * Real.sqrt N) := mul_le_mul_of_nonneg_left h4 hsN
    _ = N * K := by rw [mul_comm K, ← mul_assoc, hNN]

/-- **A bound on the small `‖·‖_c`-ball is global**, for a linear map which reads `B¹(c)` only. -/
lemma le_of_small_normC {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {μ : Fin 4} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] (T : Form1 N n →L[ℂ] E) {K r : ℝ} (hr : 0 < r)
    (hloc : ∀ B, T B = T (restrictC y h μ B)) (hT : ∀ B, normC y h μ B < r → ‖T B‖ ≤ K * normC y h μ B)
    (B : Form1 N n) : ‖T B‖ ≤ K * normC y h μ B := by
  by_cases h0 : normC y h μ B = 0
  · have hz : restrictC y h μ B = 0 := norm_eq_zero.1 h0
    rw [hloc, hz, map_zero, norm_zero, h0, mul_zero]
  · have ht : 0 < normC y h μ B := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    set t := normC y h μ B
    set s : ℝ := r / (2 * t)
    have hs : 0 < s := by positivity
    have hsB : normC y h μ ((s : ℂ) • B) = s * t := by
      rw [normC_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hlt : normC y h μ ((s : ℂ) • B) < r := by
      rw [hsB]
      have : s * t = r / 2 := by simp only [s]; field_simp
      linarith
    have h1 := hT _ hlt
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, hsB] at h1
    have h2 : s * ‖T B‖ ≤ s * (K * t) := by linarith
    exact le_of_mul_le_mul_left h2 hs

open scoped Classical in
/-- **The unit maps at a configuration small on `Q` are bounded** (`lem:unit-maps`(i), (ii)): at a bond `c = (y, μ)`
of `T^{(n+1)}` whose box lies in `Q`, `‖(Lq_c)⁻¹‖ ≤ 2L³`, `‖LQ̃B‖ ≤ C_um‖B‖_c` and `‖B̃(c₋, x)B‖ ≤ C_um‖B‖_c` at
`Mⁿ(𝐔)`. On the bonds of the box `Mⁿ(𝐔) = e^{iX₀}W` with `W` the `G`-extension of `Mⁿ(U_g)` (plaquettes at most
`20L²α`) and `X₀ ∈ 𝔤^c`, `‖X₀‖ ≤ CL²α₁` (`ulf_decomp`, `ulf_plaq`, `ulf_lieC`); `unitMaps` applies at `(W, X₀)`, the maps
read the bonds of `B¹(c)` only (`Qt_local`, `qc_local`, `Btil_congr_cfg`), and the bounds on the small ball extend by
homogeneity (`le_of_small_normC`). The numbers depend on `G` and `h`. -/
theorem unit_bounds_small [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h)
    (h28 : 28 ≤ 2 * h + 1) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n < S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      SmallWith G S n Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4), (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ Q →
        ‖Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • qc (RetainedUnit.Vq (hS S) S.mT S.k U n) y μ (hS S))‖ ≤
          2 * Lr (hS S) ^ 3 ∧
        (∀ B' : Form1 N (nn (hS S) S.mT S.k n),
          ‖((2 * hS S + 1 : ℕ) : ℂ) • Qt (RetainedUnit.Vq (hS S) S.mT S.k U n) y μ (hS S) B'‖ ≤
            Cb * normC y (hS S) μ B') ∧
        (∀ (x : BlockPaths.Pts (hS S)) (B' : Form1 N (nn (hS S) S.mT S.k n)),
          ‖Btil (RetainedUnit.Vq (hS S) S.mT S.k U n) y (hS S) x B'‖ ≤ Cb * normC y (hS S) μ B') := by
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨cp, hcp, hPl⟩ := ulf_plaq G hGc hN h hh
  obtain ⟨cl, hcl, hLie⟩ := ulf_lieC G hGc hN h hh
  obtain ⟨cum, Cum, hcum, hCum, hUM⟩ := unitMaps G hGc h 1 h28 one_pos
  set K : ℝ := ((2 * h + 1 : ℕ) : ℝ) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set m : ℝ := min c₁ (min cp (min cl (cum / (20 + C)))) with hm
  have hm0 : 0 < m := lt_min hc₁ (lt_min hcp (lt_min hcl (by positivity)))
  refine ⟨min (1 / 512) (m / K), Cum, lt_min (by norm_num) (by positivity), hCum, ?_⟩
  intro S hSh hlev n hn Q U0 B α α₁ hα hα₁ hsm hSW U hU y μ hbox
  subst hSh
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hLK : (S.L : ℝ) ^ 2 = K := by rw [hK, L_eq S]
  have h512 : α ≤ 1 / 512 := by
    have := hsm.le.trans (min_le_left _ _); linarith
  have hKs : K * (α + α₁) < m := by
    have := hsm.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hK0] at this; linarith
  set α' : ℝ := (S.L : ℝ) ^ 2 * α with hα'd
  set α₁' : ℝ := (S.L : ℝ) ^ 2 * α₁ with hα₁'d
  have hs' : α' + α₁' = K * (α + α₁) := by rw [hα'd, hα₁'d, hLK]; ring
  have hα' : 0 ≤ α' := by positivity
  have hα₁' : 0 ≤ α₁' := by positivity
  have hsm1 : α' + α₁' < c₁ := by rw [hs']; exact hKs.trans_le (min_le_left _ _)
  have hsm2 : α' + α₁' < cp := by
    rw [hs']; exact hKs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsm3 : α' + α₁' < cl := by
    rw [hs']; exact hKs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsm4 : α' + α₁' ≤ cum / (20 + C) := by
    rw [hs']; exact hKs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Ug, hUg, hUgQ⟩ := WalkLocalTransports.smallWith_gField hSW
  have hPW := WalkLocalTransports.plaqWith_of_small G (n := n) (Nat.le_succ n) hSW hα hα₁ h512 hUgQ
  have hPg : ∀ κ x, x ∈ Q → x + unit _ κ ∈ Q → U κ x = AverageHolo.moveC Ug B κ x := fun κ x h1 h2 => by
    rw [hU κ x h1 h2]
    simp only [AverageHolo.moveC, hUgQ κ x h1 h2]
  have hblk : ∀ z ∈ DeltaP y (hS S), blockN S n z ⊆ Q := fun z hz w hw => hbox (Set.mem_biUnion hz hw)
  set W : Config N (nn (hS S) S.mT S.k n) := gExt G (RetainedUnit.Vq (hS S) S.mT S.k Ug n) with hWd
  set X0 : Form1 N (nn (hS S) S.mT S.k n) := ulfX S n Ug B with hX0d
  have hdec : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q →
      RetainedUnit.Vq (hS S) S.mT S.k U n ν z = expU (Complex.I • X0 ν z) * W ν z ∧
      ‖X0 ν z‖ ≤ C * α₁' ∧ X0 ν z ∈ G.lieC ∧ RetainedUnit.Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
    intro ν z h1 h2
    obtain ⟨e, hb, hV0⟩ := hDec S rfl n hn.le Q Ug hUg B α' α₁' hα' hα₁' hsm1 hPW ν z h1 h2
    have hG : RetainedUnit.Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
      rw [hV0]; exact SFBounds.VBchain_mem _ _ _ G hGc _ hUg n ν z
    have hloc : RetainedUnit.Vq (hS S) S.mT S.k U n ν z =
        RetainedUnit.Vq (hS S) S.mT S.k (AverageHolo.moveC Ug B) n ν z :=
      Vq_local_blocks S hn.le hlev hPg h1 h2
    refine ⟨?_, hb, hLie S rfl n hn.le Q Ug hUg B α' α₁' hα' hα₁' hsm3 hPW ν z h1 h2, hG⟩
    rw [hloc, e, hWd, gExt_eq hG]
  have hplaq : ∀ μ' ν' z, z ∈ DeltaP y (hS S) → z + unit _ μ' ∈ DeltaP y (hS S) →
      z + unit _ ν' ∈ DeltaP y (hS S) → z + unit _ μ' + unit _ ν' ∈ DeltaP y (hS S) →
      hs (((plaq W μ' ν' z : GLN) : Mat) - 1) ≤ 20 * α' := by
    intro μ' ν' z h0 h1 h2 h3
    have e3 : z + unit _ ν' + unit _ μ' = z + unit _ μ' + unit _ ν' := add_right_comm _ _ _
    have g1 := (hdec μ' z (hblk _ h0) (hblk _ h1)).2.2.2
    have g2 := (hdec ν' (z + unit _ μ') (hblk _ h1) (hblk _ h3)).2.2.2
    have g3 := (hdec μ' (z + unit _ ν') (hblk _ h2) (by rw [e3]; exact hblk _ h3)).2.2.2
    have g4 := (hdec ν' z (hblk _ h0) (hblk _ h2)).2.2.2
    rw [hWd, gExt_plaq_eq _ μ' ν' z g1 g2 g3 g4]
    exact hPl S rfl n hn.le Q Ug hUg B α' α₁' hα' hα₁' hsm2 hPW μ' ν' z (hblk _ h0) (hblk _ h1) (hblk _ h2)
      (hblk _ h3)
  have hX : ∀ ν z, z ∈ DeltaP y (hS S) → z + unit _ ν ∈ DeltaP y (hS S) →
      X0 ν z ∈ G.lieC ∧ ‖X0 ν z‖ ≤ C * α₁' := fun ν z h1 h2 =>
    ⟨(hdec ν z (hblk _ h1) (hblk _ h2)).2.2.1, (hdec ν z (hblk _ h1) (hblk _ h2)).2.1⟩
  have hsum : 20 * α' + C * α₁' ≤ cum := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 + C)).1 hsm4
    have e : (α' + α₁') * (20 + C) = 20 * α' + C * α₁' + (20 * α₁' + C * α') := by ring
    nlinarith [mul_nonneg hC hα']
  obtain ⟨⟨-, hinv⟩, hQb, -, -, hBt, -⟩ := hUM (nn (hS S) S.mT S.k n) (eight_h_le_nn hh S.one_le_mT hn) y μ W X0
    (20 * α') (C * α₁') (gExt_isG G _) hplaq hX (by positivity) (by positivity) hsum
  have hagr : ∀ ν z, BondBc y (hS S) μ ν z →
      RetainedUnit.Vq (hS S) S.mT S.k U n ν z = AverageHolo.moveC W X0 ν z := fun ν z hz =>
    (hdec ν z (hblk _ (inBc_deltaP hz.1)) (hblk _ (inBc_deltaP hz.2))).1
  refine ⟨?_, fun B' => ?_, fun x B' => ?_⟩
  · rw [qc_local hroom hagr]
    exact hinv
  · rw [Qt_local hroom hagr]
    refine le_of_small_normC (((2 * hS S + 1 : ℕ) : ℂ) • Qt (AverageHolo.moveC W X0) y μ (hS S)) hcum
      (fun B'' => ?_) (fun B'' hB'' => (hQb B'' hB'').1) B'
    show ((2 * hS S + 1 : ℕ) : ℂ) • Qt (AverageHolo.moveC W X0) y μ (hS S) B'' =
      ((2 * hS S + 1 : ℕ) : ℂ) • Qt (AverageHolo.moveC W X0) y μ (hS S) (restrictC y (hS S) μ B'')
    rw [Qt_restrictC' hroom]
  · rw [Btil_congr_cfg hroom (V' := AverageHolo.moveC W X0) (fun ρ z h1 h2 =>
      hagr ρ z ⟨bm_inBc hroom (Or.inl rfl) h1, bm_inBc hroom (Or.inl rfl) h2⟩) x]
    refine le_of_small_normC (Btil (AverageHolo.moveC W X0) y (hS S) x) hcum (fun B'' => ?_)
      (fun B'' hB'' => (hBt y (Or.inl rfl) x B'' hB'').2.2) B'
    rw [Btil_restP hroom, Btil_restP hroom _ _ _ (restrictC y (hS S) μ B'')]
    congr 1
    funext ρ z
    show (if Bm y (hS S) z ∧ Bm y (hS S) (z + unit _ ρ) then B'' ρ z else 0) =
      (if Bm y (hS S) z ∧ Bm y (hS S) (z + unit _ ρ) then restrictC y (hS S) μ B'' ρ z else 0)
    split_ifs with hb
    · rw [restrictC_of_bond ⟨bm_inBc hroom (Or.inl rfl) hb.1, bm_inBc hroom (Or.inl rfl) hb.2⟩]
    · rfl

end WalkFamilies
end CoreLean

end

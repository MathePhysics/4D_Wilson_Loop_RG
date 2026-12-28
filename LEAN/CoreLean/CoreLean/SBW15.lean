module

public import CoreLean.SBW14
public import CoreLean.WalkZBound

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the locality of `Δ'_𝖺` on the local Dirichlet domain and of `Z`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): `𝒵_□` and `𝒵'_□` are formed
from the local operators of `□` and from `Δ'_𝖺` of the given sequence applied to functions which vanish outside the
Dirichlet domain `Ω_D^□` of the local sequence; these read the configuration on `□̃⁵`.
* `cubeD_ball`: the sites within `L^{j}` of the centre of a block meeting `Ω_D^□` lie in `□̃⁵` (`Ω_D^□` lies within
  `ρ₀ ≤ 5M_wa_j + L^ea_j` of the centre, `ρ₀ + 2L^{j+1}a₀ ≤ 6M_wa_j` since `L^e + 2L ≤ L^{e+1} ≤ M_w`);
* `lap_vanish`: `D^*_𝐔D_𝐔w` vanishes where `w` vanishes at the site and its neighbours;
* `DeltaS_S_loc`: `Δ'_𝖺(𝐔)w` for `w` vanishing outside `Ω_D^□` reads `□̃⁵` (the Laplacian near `Ω_D^□`,
  `Ds1D0_local`, and the constraint operator `Q'^*𝖺Q'` at the blocks meeting `Ω_D^□`, `Wf_congr_near`);
* `Zop_loc`, `Z1_loc`, `Z2_loc`: `Z = a₀^{-2}Z_□` on such `w`, `𝒵_□ = ZG_{a,□}𝒬_□` and `𝒵'_□ = ZG_{a,□}²𝒬_□` read `□̃⁵`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths SmallFieldDecay

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

include hme heM in
omit [NeZero N] in
/-- **The ball of a block meeting `Ω_D^□`**: for `p ∈ Ω_D^□`, the sites within `L^{j(y)}` of the centre `y` of the block
of `p` lie in `□̃⁵`. -/
lemma cubeD_ball (he : 1 ≤ e) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {p : Fine}
    (hp : p ∈ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (z : Fine)
    (hz : Blocks.dinf z (bc S.toDomSeq p) ≤ S.L ^ S.toDomSeq.sc (bc S.toDomSeq p)) : z ∈ enl q 5 := by
  have hρ : (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).ρ 0 =
      (5 + ((0 : ℕ) : ℝ)) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
  have hpc : dist (S.ef p) (cubeC hM hR (q := q)) ≤
      (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).ρ 0 := hp
  have h6 := rho_zero_add_le hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)
  have hs := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL1 : (1 : ℝ) ≤ S.L := by linarith
  have hscp : S.toDomSeq.sc p ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by push_cast at h6; linarith)
  have hsc : S.toDomSeq.sc (bc S.toDomSeq p) = S.toDomSeq.sc p := sc_bc S.toDomSeq p
  have hzp : Blocks.dinf z p ≤ 2 * S.L ^ ((q.1 : ℕ) + 1) := by
    have h1 := Blocks.dinf_triangle z (bc S.toDomSeq p) p
    have h2 : Blocks.dinf (bc S.toDomSeq p) p ≤ S.L ^ S.toDomSeq.sc p := by
      rw [Blocks.dinf_comm]; exact (dinf_bc_lt p).le
    rw [hsc] at hz
    have h3 : S.L ^ S.toDomSeq.sc p ≤ S.L ^ ((q.1 : ℕ) + 1) := Nat.pow_le_pow_right S.Lpos hscp
    omega
  have hdz : dist (S.ef z) (S.ef p) ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * eta S.L S.k := by
    rw [dist_ef_le_dinf]
    have : (Blocks.dinf z p : ℝ) ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by exact_mod_cast hzp
    exact mul_le_mul_of_nonneg_right this heta.le
  have hsum := sum_sp_le S (q.1 : ℕ)
  have hsM : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hLe : (S.L : ℝ) ^ e + 2 * S.L ≤ (S.L : ℝ) ^ S.mM := by
    have h1 : (S.L : ℝ) ≤ (S.L : ℝ) ^ e := by
      calc (S.L : ℝ) = (S.L : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (S.L : ℝ) ^ e := pow_le_pow_right₀ hL1 he
    have h2 : (S.L : ℝ) ^ e * 3 ≤ (S.L : ℝ) ^ (e + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left hL (by positivity)
    have h3 : (S.L : ℝ) ^ (e + 1) ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1 heM
    linarith
  have hq0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by positivity
  have hkey : (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).ρ 0 +
      2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * eta S.L S.k ≤ 6 * sM S q.1 := by
    rw [hρ, hsM]
    push_cast
    have hA : 2 * (S.L : ℝ) ^ e * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i ≤
        (S.L : ℝ) ^ e * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := by
      have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * (S.L : ℝ) ^ e)
      linarith
    have hB : ((S.L : ℝ) ^ e + 2 * S.L) * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) ≤
        (S.L : ℝ) ^ S.mM * ((S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k) := mul_le_mul_of_nonneg_right hLe hq0
    have e1 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) = (S.L : ℝ) ^ (q.1 : ℕ) * S.L := pow_succ _ _
    rw [e1]
    nlinarith
  show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1
  have := dist_triangle (S.ef z) (S.ef p) (cubeC hM hR (q := q))
  push_cast
  linarith

omit [NeZero N] in
/-- `D^*_𝐔D_𝐔w` vanishes at a site where `w` vanishes together with its neighbours. -/
lemma lap_vanish {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (w : Site n → Mat) (x : Site n) (h0 : w x = 0)
    (hp : ∀ μ, w (x + unit n μ) = 0) (hm : ∀ μ, w (x - unit n μ) = 0) :
    Ds1L a U (D0L a U w) x = 0 := by
  change Ds1 a U (D0 a U w) x = 0
  simp [Ds1, Dbw, D0, Dfw, sub_add_cancel, h0, hp, hm, Ad]

omit [NeZero N] in
/-- **The Laplacian part** of `Δ'_𝖺(𝐔)w` reads the bonds of a set `X` containing the sites within `2` of a point near
the support `C` of `w`. -/
lemma lap_loc {X C : Set Fine} (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → U μ x = U' μ x)
    (hmem : ∀ y x', y ∈ nearD S C → Blocks.dinf x' y ≤ 2 → x' ∈ X) (w : Fine → Mat)
    (hw : ∀ x, x ∉ C → w x = 0) (x : Fine) :
    Ds1L a1 U (D0L a1 U w) x = Ds1L a1 U' (D0L a1 U' w) x := by
  by_cases hx : x ∈ nearD S C
  · have hUU' : ∀ μ x', x' ∈ nearD S (nearD S C) → U μ x' = U' μ x' := by
      intro μ x' ⟨y, hy, hxy⟩
      refine hUU μ x' (hmem y x' hy (by omega)) (hmem y _ hy ?_)
      have h := dinf_add_unit x' μ
      have h' := Blocks.dinf_triangle (x' + unit _ μ) x' y
      omega
    exact Ds1D0_local hUU' a1 w hx
  · have hzero : ∀ z, Blocks.dinf x z ≤ 1 → w z = 0 := fun z hz =>
      hw z fun hzC => hx ⟨z, hzC, hz⟩
    have h0 : w x = 0 := hzero x (by rw [dinf_self'']; omega)
    have hp : ∀ μ, w (x + unit _ μ) = 0 := fun μ =>
      hzero _ (by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ)
    have hm : ∀ μ, w (x - unit _ μ) = 0 := fun μ =>
      hzero _ (by rw [Blocks.dinf_comm]; exact dinf_sub_unit x μ)
    rw [lap_vanish a1 U w x h0 hp hm, lap_vanish a1 U' w x h0 hp hm]

/-- **The constraint part** of `Δ'_𝖺(𝐔)w` reads the bonds of a set `X` containing the balls of the blocks meeting the
support `C` of `w`. -/
lemma ncon_loc (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) {X C : Set Fine}
    (U U' : Config N (SequenceAverages.N0 S)) (hUU : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → U μ x = U' μ x)
    (hball : ∀ p ∈ C, ∀ z, Blocks.dinf z (bc S.toDomSeq p) ≤ S.L ^ S.toDomSeq.sc (bc S.toDomSeq p) → z ∈ X)
    (w : Fine → Mat) (hw : ∀ x, x ∉ C → w x = 0) (x : Fine) :
    Ncon S.toDomSeq (Wf S U) w x = Ncon S.toDomSeq (Wf S U') w x := by
  classical
  have hy := SFBounds.bc_mem_detB S x
  by_cases hB : ∃ z ∈ Blk S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq x)) (bc S.toDomSeq x), z ∈ C
  · obtain ⟨p, hpB, hpC⟩ := hB
    have hbp : bc S.toDomSeq p = bc S.toDomSeq x := (sc_mem_blk S.toDomSeq hy hpB).2
    have hW : ∀ z, Wf S U (bc S.toDomSeq x) z = Wf S U' (bc S.toDomSeq x) z := fun z =>
      Wf_congr_near hnn hUU hy (fun z' hz' => by
        rw [← hbp] at hz'
        exact hball p hpC z' hz') z
    unfold Ncon
    rw [avgW_blk S.toDomSeq _ hy, avgW_blk S.toDomSeq _ hy, hW x]
    simp only [hW]
  · have hz : ∀ z ∈ Blk S.toDomSeq (S.toDomSeq.sc (bc S.toDomSeq x)) (bc S.toDomSeq x), w z = 0 :=
      fun z hzB => hw z fun hzC => hB ⟨z, hzB, hzC⟩
    have hav : ∀ V : Config N (SequenceAverages.N0 S), avgW S.toDomSeq (Wf S V) (bc S.toDomSeq x) w = 0 := by
      intro V
      rw [avgW_blk S.toDomSeq _ hy]
      refine (congrArg _ (Finset.sum_eq_zero fun z hzB => ?_)).trans (smul_zero _)
      rw [hz z hzB]
      simp [Ad]
    unfold Ncon
    rw [hav U, hav U']
    simp [Ad]

/-- **`Δ'_𝖺(𝐔)w` reads the bonds of `X`** for `w` vanishing outside `C`, when `X` contains the sites within `2` of
the points near `C` and the balls of the blocks meeting `C`. -/
lemma DeltaS_S_loc_gen (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) {X C : Set Fine}
    (U U' : Config N (SequenceAverages.N0 S)) (hUU : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → U μ x = U' μ x)
    (hmem : ∀ y x', y ∈ nearD S C → Blocks.dinf x' y ≤ 2 → x' ∈ X)
    (hball : ∀ p ∈ C, ∀ z, Blocks.dinf z (bc S.toDomSeq p) ≤ S.L ^ S.toDomSeq.sc (bc S.toDomSeq p) → z ∈ X)
    (w : Fine → Mat) (hw : ∀ x, x ∉ C → w x = 0) :
    DeltaS S.toDomSeq U (Wf S U) w = DeltaS S.toDomSeq U' (Wf S U') w := by
  funext x
  have h1 := congrFun (DeltaS_eq S.toDomSeq U (Wf S U) w) x
  have h2 := congrFun (DeltaS_eq S.toDomSeq U' (Wf S U') w) x
  rw [h1, h2, Pi.add_apply, Pi.add_apply, lap_loc U U' hUU hmem w hw x, ncon_loc hnn U U' hUU hball w hw x]

include hme heM in
/-- **`Δ'_𝖺(𝐔)w` reads `□̃⁵`** for `w` vanishing outside `Ω_D^□`. -/
lemma DeltaS_S_loc (he : 1 ≤ e) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) (w : Fine → Mat)
    (hw : ∀ x, x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM → w x = 0) :
    DeltaS S.toDomSeq U (Wf S U) w = DeltaS S.toDomSeq U' (Wf S U') w := by
  -- the ball `cubeD` is the local Dirichlet domain of `□` on the torus
  have hq₀ := inDdir_univ hD hq
  have hCs := scalarCubeDir_univ hM hR hme heM (Or.inl rfl) hq₀
  refine DeltaS_S_loc_gen hnn U U' hUU (fun y x' hy hxy => ?_) (fun p hp z hz => cubeD_ball hme heM hD he hq hp z hz)
    w hw
  rw [← hCs] at hy
  exact nearD_cubeDir_mem hme heM _ hq₀ S hy hxy

end WalkFamilies
end CoreLean

end

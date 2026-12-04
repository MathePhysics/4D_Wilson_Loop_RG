import CoreLean.WalkDirichletScalarSquare
import CoreLean.WalkClippedBlockKernel
import CoreLean.WalkUnitsL2W

/-! The middle term of the Dirichlet block remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat

private theorem block_transpose_apply (U : Config N (SequenceAverages.N0 S))
    (f : Form) (x : Fine) :
    Qsd S U f x = Ad (Wf S U (bc S.toDomSeq x) x)⁻¹ (f (bc S.toDomSeq x)) := by
  have hf : Qsd S U f = QpStar S (Wf S U) (extB S (RpL S f)) := QpseqStar_eq S U (RpL S f)
  rw [hf]
  change Ad (Wf S U (bc S.toDomSeq x) x)⁻¹ (extB S (RpL S f) (bc S.toDomSeq x)) = _
  rw [extB_RpL S f, ite_eq_left (bc_mem_detB S x)]

open Classical in
/-- The transpose of the block average applied to a one-point datum. -/
theorem block_transpose_single_apply (U : Config N (SequenceAverages.N0 S))
    (y : Bp S) (Z : Mat) (x : Fine) :
    Qsd S U (Pi.single y.1 Z) x =
      if x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 then Ad (Wf S U y.1 x)⁻¹ Z else 0 := by
  rw [block_transpose_apply]
  by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1
  · rw [ite_eq_left hx, bc_of_mem_blk S.toDomSeq y.2 hx, Pi.single_eq_same]
  · have hne : bc S.toDomSeq x ≠ y.1 := fun h => hx (h ▸ mem_blk_bc S x)
    rw [ite_eq_right hx, Pi.single_eq_of_ne hne]
    simp [Ad]

/-- The source for a single block datum is supported on that block, and
its supremum is bounded by twice the norm of the datum. -/
theorem block_transpose_single_bounds (U : Config N (SequenceAverages.N0 S))
    (y : Bp S) (Z : Mat)
    (hW : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, ‖Ad (Wf S U y.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    let f := Qsd S U (Pi.single y.1 Z)
    (∀ x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, f x = 0) ∧
      (∀ x, ‖f x‖ ≤ 2 * ‖Z‖) := by
  intro f
  refine ⟨?_, ?_⟩
  · intro x hx
    change Qsd S U (Pi.single y.1 Z) x = 0
    rw [block_transpose_single_apply U y Z x, ite_eq_right hx]
  · intro x
    change ‖Qsd S U (Pi.single y.1 Z) x‖ ≤ _
    rw [block_transpose_single_apply U y Z x]
    split_ifs with hx
    · exact hW x hx
    · rw [norm_zero]
      positivity

/-- Block basis expansion of the data read by the transpose of the average. -/
theorem block_transpose_sum_single (U : Config N (SequenceAverages.N0 S)) (f : Form) :
    Qsd S U f = ∑ y : Bp S, Qsd S U (Pi.single y.1 (f y.1)) := by
  classical
  rw [← map_sum]
  funext x
  rw [block_transpose_apply, block_transpose_apply, Finset.sum_apply]
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have h : (∑ p : Bp S, (Pi.single p.1 (f p.1) : Form) y.1) = f y.1 := by
    rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _), Pi.single_eq_same]
    intro p _ hp
    have hne : y.1 ≠ p.1 := fun hp' => hp (Subtype.ext hp'.symm)
    rw [Pi.single_eq_of_ne hne]
  exact congrArg (Ad (Wf S U (bc S.toDomSeq x) x)⁻¹) h.symm

set_option maxHeartbeats 2200000 in
-- The determining blocks of the local and given sequences have dependent indices.
/-- A single retained datum near the cutoff gives a source in one local
block. Both propagators read the same projected version of this source. -/
theorem block_middle_source (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y₀ : Fine) (hy₀ : y₀ ∈ BD S (S.ef ⁻¹' ΩD))
    (hy : dist (S.ef y₀) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1) (Z : Mat) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    let w : Form := Qsd S U (blockSiteCorner hG S D (Pi.single y₀ Z))
    let g := piF0 hG C w
    y₀ ∈ detB T.toDomSeq ∧ piF0 hG C g = g ∧ piF0 hG D w = g ∧
      (∀ x : Fine, bc T.toDomSeq x ≠ y₀ → g x = 0) ∧
      ∀ x : Fine, ‖g x‖ ≤ 2 * (Real.sqrt N * (Real.sqrt N * ‖Z‖)) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := S.ef ⁻¹' ΩD
  let C : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let v : Form := blockSiteCorner hG S D (Pi.single y₀ Z)
  let w : Form := Qsd S U v
  let g : Form := piF0 hG C w
  have hyS := BD_sub S D hy₀
  have hyC := (block_data_clip_near_iff hM hR hme heM hD hq hy).2 hy₀
  have hyT := BD_sub T C hyC
  have hsize := sM_pos (S := S) q.1
  have hsc := sc_near_eq hM hR hqt hme heM
    (show dist (S.ef y₀) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 by linarith)
  have hCD : C ⊆ D := by
    dsimp only [C, scalarCubeDir]
    simp only [dite_eq_left hq]
    exact Set.inter_subset_left
  have hzero : piProj hG (0 : Mat) = 0 := by
    simpa using proj_smul hG (0 : ℂ) (0 : Mat)
  have hv0 (z : Fine) (hz : z ≠ y₀) : v z = 0 := by
    simp [v, blockSiteCorner_apply, Pi.single_eq_of_ne hz, hzero]
  have hw0 (x : Fine) (hx : bc S.toDomSeq x ≠ y₀) : w x = 0 := by
    rw [show w x = Qsd S U v x from rfl, block_transpose_apply, hv0 _ hx]
    simp [Ad]
  have hblk (x : Fine) (hx : bc S.toDomSeq x = y₀) :
      (x : Site (SequenceAverages.N0 T)) ∈ Blk T.toDomSeq (T.toDomSeq.sc y₀) y₀ := by
    change x ∈ Blk S.toDomSeq (T.toDomSeq.sc y₀) y₀
    rw [hsc, ← hx]
    exact mem_blk_bc S x
  refine ⟨hyT, piF0_idem hG C w, ?_, ?_, ?_⟩
  · funext x
    change D.indicator (fun z => piProj hG (w z)) x = C.indicator (fun z => piProj hG (w z)) x
    by_cases hx : bc S.toDomSeq x = y₀
    · have hxC : x ∈ C := ((mem_BD T).1 hyC).2 x (hblk x hx)
      rw [Set.indicator_of_mem (hCD hxC), Set.indicator_of_mem hxC]
    · by_cases hxD : x ∈ D <;> by_cases hxC : x ∈ C <;>
        simp [hxD, hxC, hw0 x hx, hzero]
  · intro x hx
    have hxS : bc S.toDomSeq x ≠ y₀ := fun h => hx (bc_of_mem_blk T.toDomSeq hyT (hblk x h))
    change C.indicator (fun z => piProj hG (w z)) x = _
    by_cases hxC : x ∈ C <;> simp [hxC, hw0 x hxS, hzero]
  · intro x
    change ‖C.indicator (fun z => piProj hG (w z)) x‖ ≤ _
    by_cases hxC : x ∈ C
    · rw [Set.indicator_of_mem hxC]
      by_cases hx : bc S.toDomSeq x = y₀
      · have hSblk : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y₀) y₀ := by
          rw [← hx]
          exact mem_blk_bc S x
        have hZ : v y₀ = piProj hG Z := by
          rw [show v y₀ = blockSiteCorner hG S D (Pi.single y₀ Z) y₀ from rfl,
            blockSiteCorner_apply, ite_eq_left hy₀, Pi.single_eq_same]
        have hwval : w x = Ad (Wf S U y₀ x)⁻¹ (piProj hG Z) := by
          rw [show w x = Qsd S U v x from rfl, block_transpose_apply, hx, hZ]
        calc
          _ ≤ Real.sqrt N * ‖w x‖ := WalkGSeries.norm_piProj_le hG _
          _ ≤ Real.sqrt N * (2 * ‖piProj hG Z‖) := by
            rw [hwval]
            exact mul_le_mul_of_nonneg_left (hWS y₀ hyS x hSblk _).2 (Real.sqrt_nonneg _)
          _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (WalkGSeries.norm_piProj_le hG Z) (by norm_num)) (Real.sqrt_nonneg _)).trans
            (le_of_eq (by ring))
      · rw [hw0 x hx, hzero, norm_zero]
        positivity
    · rw [Set.indicator_of_notMem hxC, norm_zero]
      positivity

/-- Coefficient of the middle difference, including its small exponential
in the large-block size. -/
noncomputable def blockMiddleCoeff (S T : SeqDom) (N : ℕ) (α C1 C2 : ℝ) : ℝ :=
  let δ := dsf0 S
  let c := (S.toContSeq).c1 (7 / 16) δ
  let r := 48 * max 0 (Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM) * c
  let B := (SequenceAverages.a0 S ^ 2 * Real.sqrt N) *
    (48 * max 0 (scalarValueCoeff S N δ) * c / (1 - r))
  let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N δ)
  let K := B * ((SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * δ)))
  let Cmid := 2 * Real.sqrt N * (2 * (Real.sqrt N * Real.sqrt N)) *
    (B * (K * Bl * (S.L : ℝ) ^ 2 * (S.toContSeq).c1 (7 / 64) δ) +
      (S.L : ℝ) ^ 4 * (K * Bl ^ 2 * (T.toContSeq).c1 (7 / 16) δ))
  let ℓ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2
  Cmid * Real.exp (-(7 / 32 * δ * ℓ))

set_option maxHeartbeats 4500000 in
-- The two data compressions and both Green operators use the physical units.
 /-- Kernel estimate for the middle difference in the first block remainder
on a retained datum near the cube. The cutoff moves the local maximum
spacing to the output block at cost `L⁴`. -/
theorem block_middle_entry (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 7 / 32 * dsf0 S)
    (hsumS : (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (T.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (y y₀ : Bp S) (hy₀ : y₀.1 ∈ BD S (S.ef ⁻¹' ΩD))
    (hy : dist (S.ef y₀.1) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1)
    (Z : Mat) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let X := blockSiteOp hG S D U
    let Y := blockDirichletMixed hM hR hme heM hD hG U q
    ‖((chiq hM hR q : Module.End ℂ Form) * (X - Y)) (Pi.single y₀.1 Z) y.1‖ ≤
      blockMiddleCoeff S T N α C1 C2 * (S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1) *
        (Real.exp (-(7 / 64 * dsf0 S * S.dF y.1 y₀.1)) * ‖Z‖) := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := S.ef ⁻¹' ΩD
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let E := blockSiteCorner hG S D
  let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Module.End ℂ Form := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
  let X := blockSiteOp hG S D U
  let Y := blockDirichletMixed hM hR hme heM hD hG U q
  let δ := dsf0 S
  let c := (S.toContSeq).c1 (7 / 16) δ
  let r := 48 * max 0 (Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM) * c
  let B := (SequenceAverages.a0 S ^ 2 * Real.sqrt N) *
    (48 * max 0 (scalarValueCoeff S N δ) * c / (1 - r))
  let Bl := SequenceAverages.a0 T ^ 2 * Real.sqrt N * max 0 (scalarValueCoeff T N δ)
  let K := B * ((SequenceAverages.a0 S ^ 2)⁻¹ * Real.sqrt N * 32 * Real.exp (6 * (7 / 16 * δ)))
  let cS := (S.toContSeq).c1 (7 / 64) δ
  let cT := (T.toContSeq).c1 (7 / 16) δ
  let A₄ := B * (K * Bl * (S.L : ℝ) ^ 2 * cS)
  let A₂ := K * Bl ^ 2 * cT
  let k := 2 * (Real.sqrt N * Real.sqrt N)
  let ℓ := (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2
  let eM := Real.exp (-(7 / 32 * δ * ℓ))
  let eD := Real.exp (-(7 / 64 * δ * S.dF y.1 y₀.1))
  let a := (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1)
  let J := (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1))
  let m := 2 * (Real.sqrt N * (Real.sqrt N * ‖Z‖))
  let φ : Form := Pi.single y₀.1 Z
  let w : Form := Qsd S U (E φ)
  let g : Form := piF0 hG C w
  let t : Form := F (F g) - Fl (Fl g)
  have hδ : 0 < δ := dsf0_pos S
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hcS : 0 ≤ cS := by dsimp only [cS, Summation.ContSeq.c1]; positivity
  have hcT : 0 ≤ cT := by dsimp only [cT, Summation.ContSeq.c1]; positivity
  have hr : r < 1 := by
    let p := Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM
    change 48 * max 0 p * c < 1
    by_cases hp : 0 ≤ p
    · simpa only [max_eq_right hp] using hsmall
    · simp [max_eq_left (le_of_not_ge hp)]
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hBl : 0 ≤ Bl := by dsimp only [Bl]; positivity
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hA₄ : 0 ≤ A₄ := by dsimp only [A₄]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have heM₀ : 0 ≤ eM := (Real.exp_pos _).le
  have heD₀ : 0 ≤ eD := (Real.exp_pos _).le
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hpow : a ^ 2 = (S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1) := by
    dsimp only [a]
    rw [← pow_mul]
    congr 1
    omega
  rw [← hpow]
  change ‖((chiq hM hR q : Module.End ℂ Form) * (X - Y)) φ y.1‖ ≤
    2 * Real.sqrt N * k * (A₄ + (S.L : ℝ) ^ 4 * A₂) * eM * a ^ 2 * (eD * ‖Z‖)
  have hb : 0 ≤ 2 * Real.sqrt N * k * (A₄ + (S.L : ℝ) ^ 4 * A₂) *
      eM * a ^ 2 * (eD * ‖Z‖) := by positivity
  by_cases hyχ : chiC hM hR (q := q) y.1 = 0
  · change ‖(chiC hM hR (q := q) y.1 : ℂ) • ((X - Y) φ y.1)‖ ≤ _
    simpa [hyχ] using hb
  have hJ : J ≤ (S.L : ℝ) ^ 4 * a := by
    have hv := chiC_near hM hR y.1 hyχ
    have hs := sM_pos (S := S) q.1
    have hj := sc_ge_of_near hM hR hqt
      (show dist (S.ef y.1) (cubeC (S := S) hM hR (q := q)) ≤ 10 * sM S q.1 by linarith)
    dsimp only [J, a]
    rw [← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast S.Lpos) (by omega)
  obtain ⟨hyT, hg, hgw, hgsupp, hgm⟩ := block_middle_source hM hR hme heM hD hG U q hq
    hWS y₀.1 hy₀ hy Z
  change piF0 hG D w = g at hgw
  have hFn : F g = F w := by
    rw [← hgw]
    exact (Gp_supp S hG U 1 D _ _ w).2
  have hFln : Fl g = Fl w := (Gp_supp T hG U 1 C _ _ w).2
  have hY : Y = blockSiteKernel hG S D U Fl := by
    simp only [Y, blockDirichletMixed, dite_eq_left hq]
    rfl
  have hXY : (X - Y) φ = E (Qd S U t) := by
    rw [hY]
    change E (Qd S U (F (F w))) - E (Qd S U (Fl (Fl w))) = E (Qd S U t)
    rw [← hFn, ← hFln, ← map_sub, ← map_sub]
  have ht : nrmB S t y ≤ (A₄ + (S.L : ℝ) ^ 4 * A₂) * a ^ 2 * (m * (eM * eD)) := by
    refine nrmB_le_of (by positivity) fun x hx => ?_
    have hv := block_green_clip_square_quantitative hG hM hR hme heM hD U hM3
      hC10 hC1 hC20 hC2 hsum hframe hK hsmall hcomm q hq hU hWS hWT hcommT
      hε hsumS hsumT y₀.1 hyT hy g hg hm hgm hgsupp x
    dsimp only at hv
    rw [bc_of_mem_blk S.toDomSeq y.2 hx, sc_of_mem_blk S y.2 hx] at hv
    calc
      _ ≤ (A₄ * a ^ 2 + (a * A₂) * J) * (m * (eM * eD)) := by
        refine hv.trans (le_of_eq ?_)
        dsimp only [A₄, A₂, a, J, eD, eM, cS, cT]
        ring
      _ ≤ (A₄ * a ^ 2 + (a * A₂) * ((S.L : ℝ) ^ 4 * a)) * (m * (eM * eD)) := by
        gcongr
      _ = _ := by ring
  have hQ := Qd_le S U hWS t y
  change ‖Qd S U t y.1‖ ≤ 2 * nrmB S t y at hQ
  change ‖(chiC hM hR (q := q) y.1 : ℂ) • ((X - Y) φ y.1)‖ ≤ _
  rw [hXY]
  by_cases hyD : y.1 ∈ BD S D
  · rw [show E (Qd S U t) y.1 = piProj hG (Qd S U t y.1) by
        change blockSiteCorner hG S D (Qd S U t) y.1 = _
        rw [blockSiteCorner_apply, ite_eq_left hyD]]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ 1 * ‖piProj hG (Qd S U t y.1)‖ :=
        mul_le_mul_of_nonneg_right (chiC_abs hM hR y.1) (norm_nonneg _)
      _ ≤ Real.sqrt N * (2 * nrmB S t y) := by
        rw [one_mul]
        exact (WalkGSeries.norm_piProj_le hG _).trans
          (mul_le_mul_of_nonneg_left hQ (Real.sqrt_nonneg _))
      _ ≤ Real.sqrt N * (2 * ((A₄ + (S.L : ℝ) ^ 4 * A₂) * a ^ 2 * (m * (eM * eD)))) := by
        gcongr
      _ = _ := by dsimp only [m, k]; ring
  · rw [show E (Qd S U t) y.1 = 0 by
        change blockSiteCorner hG S D (Qd S U t) y.1 = 0
        rw [blockSiteCorner_apply, ite_eq_right hyD],
      smul_zero, norm_zero]
    exact hb

/-- A linear operator reading only retained data satisfies a block bound
on a given input set if its single-datum entries satisfy that bound. -/
theorem block_data_BBon_of_single (D : Set Fine) (A : Module.End ℂ Form)
    (hA : A * blockSiteCorner hG S D = A) (I : Finset (Bp S))
    {B θ : ℝ} {p : ℤ}
    (hentry : ∀ y z : Bp S, z ∈ I → ∀ Z : Mat,
      ‖A (Pi.single z.1 Z) y.1‖ ≤ B * aB S y ^ p * (Real.exp (-(θ * dB S y z)) * ‖Z‖)) :
    BBon (aB S) (dB S) A (nrmD S) (nrmD S) Finset.univ I I B p θ := by
  classical
  intro f hf y
  refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
  let sum : Form := ∑ z ∈ I, Pi.single z.1 (f z.1)
  let E := blockSiteCorner hG S D
  have hsum : E sum = E f := by
    funext x
    change blockSiteCorner hG S D sum x = blockSiteCorner hG S D f x
    rw [blockSiteCorner_apply, blockSiteCorner_apply]
    by_cases hx : x ∈ BD S D
    · rw [ite_eq_left hx, ite_eq_left hx]
      let z : Bp S := ⟨x, BD_sub S D hx⟩
      have hothers : ∀ u ∈ I, u ≠ z → (Pi.single u.1 (f u.1) : Form) x = 0 :=
        fun u _ hu => Pi.single_eq_of_ne (fun he => hu (Subtype.ext he.symm)) _
      have hvalue : sum x = f x := by
        dsimp only [sum]
        rw [Finset.sum_apply]
        rw [Finset.sum_eq_single z hothers]
        · exact Pi.single_eq_same _ _
        · intro hzi
          have hz0 : ‖f x‖ = 0 := hf z hzi
          rw [show z.1 = x from rfl, Pi.single_eq_same]
          exact norm_eq_zero.mp hz0
      rw [hvalue]
    · rw [ite_eq_right hx, ite_eq_right hx]
  have hAsum : A sum = A f := by
    calc
      _ = (A * E) sum := congrArg (fun M : Module.End ℂ Form => M sum) hA.symm
      _ = (A * E) f := congrArg (fun v : Form => A v) hsum
      _ = _ := congrArg (fun M : Module.End ℂ Form => M f) hA
  change ‖A f y.1‖ ≤ B * aB S y ^ p * ∑ z ∈ I, Real.exp (-(θ * dB S y z)) * ‖f z.1‖
  rw [← hAsum]
  dsimp only [sum]
  rw [map_sum, Finset.sum_apply, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => hentry y z hz (f z.1))

/-- The data-corner estimate for the middle factor on inputs supported in
the near-cube retained data. -/
theorem block_middle_bound_on (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 7 / 32 * dsf0 S)
    (hsumS : (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (T.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (I : Finset (Bp S))
    (hI : ∀ z ∈ I, z.1 ∈ BD S (S.ef ⁻¹' ΩD) ∧
      dist (S.ef z.1) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let X := blockSiteOp hG S D U
    let Y := blockDirichletMixed hM hR hme heM hD hG U q
    let A := (chiq hM hR q : Module.End ℂ Form) * (X - Y)
    BBon (aB S) (dB S) A (nrmD S) (nrmD S) Finset.univ I I
      (blockMiddleCoeff S T N α C1 C2) 4 (7 / 64 * dsf0 S) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let E := blockSiteCorner hG S D
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let X := blockSiteOp hG S D U
  let Y := blockDirichletMixed hM hR hme heM hD hG U q
  let χ : Module.End ℂ Form := chiq hM hR q
  have hcorner (F : Module.End ℂ Form) : blockSiteKernel hG S D U F * E =
      blockSiteKernel hG S D U F := by
    unfold blockSiteKernel
    rw [mul_assoc, blockSiteCorner_idem]
  have hX : X * E = X := hcorner _
  have hY : Y * E = Y := by
    have hYeq : Y = blockSiteKernel hG S D U
        (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C) := by
      simp only [Y, blockDirichletMixed, dite_eq_left hq]
      rfl
    rw [hYeq]
    exact hcorner _
  have hA : (χ * (X - Y)) * E = χ * (X - Y) := by
    rw [mul_assoc, sub_mul, hX, hY]
  refine block_data_BBon_of_single hG D _ hA I fun y z hz Z => ?_
  obtain ⟨hzD, hnear⟩ := hI z hz
  have hv := block_middle_entry hM hR hme heM hD hG U hM3 hC10 hC1 hC20 hC2
    hsum hframe hK hsmall hcomm q hq hU hWS hWT hcommT hε hsumS hsumT y z hzD hnear Z
  have hpow : aB S y ^ (4 : ℤ) = (S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1) := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
    unfold aB
    rw [← pow_mul']
  rw [hpow]
  exact hv

set_option maxHeartbeats 2400000 in
-- The local and global data projections coincide after the cutoff.
/-- The windowed local inverse preserves the global data corner on both sides. -/
theorem blockDirichlet_windowed_inv_fixed (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let H : Module.End ℂ Form := hCDir S hM hR hD q
    let L := blockDirichletLocalInv hM hR hme heM hD hG U q
    let E := blockSiteCorner hG S (S.ef ⁻¹' ΩD)
    let A := H * L * H
    A * E = A ∧ E * A = A := by
  dsimp only
  let H : Module.End ℂ Form := hCDir S hM hR hD q
  let D := S.ef ⁻¹' ΩD
  let E := blockSiteCorner hG S D
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
  let El : Module.End ℂ Form := blockSiteCorner hG T C
  let L := blockDirichletLocalInv hM hR hme heM hD hG U q
  have hEq : E * H = El * H := block_corner_on_h hM hR hme heM hD hG q hq
  have hEcomm : E * H = H * E := blockSiteCorner_hmul hG S D (hWDir S hM hR hD q)
  have hElcomm : El * H = H * El := blockSiteCorner_hmul hG T C (hWDir S hM hR hD q)
  have hL : L = blockSiteInverse hG T C U := by
    dsimp only [L, blockDirichletLocalInv]
    exact dite_eq_left hq
  have hLe : L * El = L := by rw [hL]; exact blockSiteInverse_corner hG T C U
  have hElL : El * L = L := by rw [hL]; exact blockSiteCorner_inverse hG T C U
  change (H * L * H) * E = H * L * H ∧ E * (H * L * H) = H * L * H
  constructor
  · rw [mul_assoc (H * L) H E, ← hEcomm, hEq, ← mul_assoc (H * L) El H,
      mul_assoc H L El, hLe]
  · rw [← mul_assoc E (H * L) H, ← mul_assoc E H L, hEq, hElcomm, mul_assoc H El L, hElL]

open scoped Classical in
set_option maxHeartbeats 3100000 in
-- The compressed local inverse reads and returns the cutoff data.
/-- The local inverse with its two cutoffs has a block estimate supported
on the retained determining points of the cutoff. -/
theorem blockDirichlet_windowed_inv_bound (U : Config N (SequenceAverages.N0 S))
    {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
          (Pi.single b' Z) b) ≤ K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let H : Module.End ℂ Form := hCDir S hM hR hD q
    let L := blockDirichletLocalInv hM hR hme heM hD hG U q
    let I := blockDirichletCutoffData hM hR hD q
    BB (aB S) (dB S) (H * L * H : Module.End ℂ Form) (nrmD S) (nrmD S) I I
      (Real.sqrt N * K) (-4) θ := by
  classical
  dsimp only
  let H : Module.End ℂ Form := hCDir S hM hR hD q
  let D := S.ef ⁻¹' ΩD
  let E := blockSiteCorner hG S D
  let L := blockDirichletLocalInv hM hR hme heM hD hG U q
  let I := blockDirichletCutoffData hM hR hD q
  let A := H * L * H
  have ⟨hread, hkeep⟩ : A * E = A ∧ E * A = A :=
    blockDirichlet_windowed_inv_fixed hM hR hme heM hD hG U q hq
  have hbound := block_data_BBon_of_single hG D A hread I
    (B := Real.sqrt N * K) (θ := θ) (p := -4) (fun y z _ W => by
      have hv := blockDirichlet_windowed_inv_entry hM hR hme heM hD hG U hK hθ hloc q y z W
      have he : aB S y ^ (-4 : ℤ) = (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ := by
        rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
        unfold aB
        rw [← pow_mul']
      rw [he]
      exact hv.trans (le_of_eq (by unfold dB; ring)))
  change BB (aB S) (dB S) A (nrmD S) (nrmD S) I I (Real.sqrt N * K) (-4) θ
  intro f y
  refine ⟨fun hy => ?_, fun _ => ?_⟩
  · have hm : ¬ (y.1 ∈ BD S D ∧ hWDir S hM hR hD q y.1 ≠ 0) :=
      fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
    change ‖A f y.1‖ = 0
    by_cases hD' : y.1 ∈ BD S D
    · have hW : hWDir S hM hR hD q y.1 = 0 := by by_contra h; exact hm ⟨hD', h⟩
      change ‖(hWDir S hM hR hD q y.1 : ℂ) • L (H f) y.1‖ = 0
      simp [hW]
    · have h := congrFun (LinearMap.congr_fun hkeep f) y.1
      change blockSiteCorner hG S D (A f) y.1 = A f y.1 at h
      rw [blockSiteCorner_apply, ite_eq_right hD'] at h
      rw [← h, norm_zero]
  · let g : Form := fun x => if x ∈ BD S D ∧ hWDir S hM hR hD q x ≠ 0 then f x else 0
    have hg (z : Bp S) (hz : z ∉ I) : nrmD S g z = 0 := by
      have he : ¬ (z.1 ∈ BD S D ∧ hWDir S hM hR hD q z.1 ≠ 0) :=
        fun h => hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
      simp [nrmD, g, he]
    have hf (z : Bp S) (hz : z ∈ I) : nrmD S g z = nrmD S f z := by
      have he : z.1 ∈ BD S D ∧ hWDir S hM hR hD q z.1 ≠ 0 := (Finset.mem_filter.mp hz).2
      simp [nrmD, g, he]
    have hmask : H (E g) = H (E f) := by
      funext x
      change (hWDir S hM hR hD q x : ℂ) • blockSiteCorner hG S D g x =
        (hWDir S hM hR hD q x : ℂ) • blockSiteCorner hG S D f x
      rw [blockSiteCorner_apply, blockSiteCorner_apply]
      by_cases hx : x ∈ BD S D
      · by_cases hW : hWDir S hM hR hD q x = 0 <;> simp [g, hx, hW]
      · simp [hx]
    have hAg : A g = A f := by
      calc
        _ = (A * E) g := congrArg (fun M : Module.End ℂ Form => M g) hread.symm
        _ = (A * E) f := congrArg (fun v : Form => H (L v)) hmask
        _ = _ := congrArg (fun M : Module.End ℂ Form => M f) hread
    have hh := (hbound g hg y).2 (Finset.mem_univ y)
    have hsum : (∑ z ∈ I, Real.exp (-(θ * dB S y z)) * nrmD S g z) =
        ∑ z ∈ I, Real.exp (-(θ * dB S y z)) * nrmD S f z :=
      Finset.sum_congr rfl fun z hz => congrArg _ (hf z hz)
    rw [hAg, hsum] at hh
    exact hh

open scoped Classical in
set_option maxHeartbeats 3200000 in
-- The left and right factors share exactly the retained cutoff data.
/-- The middle contribution to the first block remainder has order zero
and retains the small exponential from the scalar comparison. -/
theorem blockDirichlet_middle_remainder_bound (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      Nonempty (ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U α (dsf0 S)))
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 7 / 32 * dsf0 S)
    (hsumS : (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (T.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    {K θ c' : ℝ} (hKc : 0 ≤ K) (hθ : 0 ≤ θ)
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
          (Pi.single b' Z) b) ≤ K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (hspacing : (4 : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤
      min (7 / 64 * dsf0 S) θ / 4)
    (hsums : ∀ y : Bp S, ∑ z : Bp S,
      Real.exp (-(min (7 / 64 * dsf0 S) θ / 4 * dB S y z)) ≤ c') :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let H : Module.End ℂ Form := hCDir S hM hR hD q
    let L := blockDirichletLocalInv hM hR hme heM hD hG U q
    let X := blockSiteOp hG S D U
    let Y := blockDirichletMixed hM hR hme heM hD hG U q
    let A := (chiq hM hR q : Module.End ℂ Form) * (X - Y) * (H * L * H)
    let I := blockDirichletCutoffData hM hR hD q
    BB (aB S) (dB S) A (nrmD S) (nrmD S) Finset.univ I
      (c' * (S.L : ℝ) ^ 4 * (blockMiddleCoeff S T N α C1 C2 * (Real.sqrt N * K))) 0
      (min (7 / 64 * dsf0 S) θ / 2) := by
  classical
  dsimp only
  let I := blockDirichletCutoffData hM hR hD q
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let δ := dsf0 S
  let c := (S.toContSeq).c1 (7 / 16) δ
  let p := Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 p * c
  let b := blockMiddleCoeff S T N α C1 C2
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let rate := min (7 / 64 * δ) θ
  have hδ := (dsf0_pos S).le
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hr : r < 1 := by
    change 48 * max 0 p * c < 1
    by_cases hp : 0 ≤ p
    · simpa only [max_eq_right hp] using hsmall
    · simp [max_eq_left (le_of_not_ge hp)]
  have hb : 0 ≤ b := by
    have hd : 0 < 1 - r := sub_pos.mpr hr
    dsimp only [b, blockMiddleCoeff]
    have hden : 0 < 1 - 48 * max 0 (Cw S N δ α C1 C2 / (S.L : ℝ) ^ S.mM) * c := hd
    have hcS : 0 ≤ (S.toContSeq).c1 (7 / 64) δ := by
      unfold Summation.ContSeq.c1
      positivity
    have hcT : 0 ≤ (T.toContSeq).c1 (7 / 16) δ := by
      unfold Summation.ContSeq.c1
      positivity
    positivity
  have hI (z : Bp S) (hz : z ∈ I) : z.1 ∈ BD S (S.ef ⁻¹' ΩD) ∧
      dist (S.ef z.1) (cubeC (S := S) hM hR (q := q)) ≤ 2 * sM S q.1 := by
    have ⟨hD', hn⟩ := (Finset.mem_filter.mp hz).2
    have hn' := dist_lt_of_hW_ne hM hR (dir_cutoff_ne_zero hM hR hD hn)
    exact ⟨hD', by linarith [sM_pos (S := S) q.1]⟩
  have h₁ := block_middle_bound_on hM hR hme heM hD hG U hM3 hC10 hC1 hC20 hC2
    hsum hframe hK hsmall hcomm q hq hU hWS hWT hcommT hε hsumS hsumT I hI
  have h₂ := blockDirichlet_windowed_inv_bound hM hR hme heM hD hG U hKc hθ hloc q hq
  have hrate : 0 ≤ rate := le_min (by positivity) hθ
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε₀ : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hnD : ∀ (v : Form) y, 0 ≤ nrmD S v y := nrmD_nonneg S
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := dB_nonneg S
  have h₁' := BBon_rate_mono hd hnD (fun y _ => mul_nonneg hb (zpow_pos (aB_pos S y) _).le)
    (min_le_left (7 / 64 * δ) θ) h₁
  have h₂' := BB_rate_mono hd hnD
    (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le)
    (min_le_right (7 / 64 * δ) θ) h₂
  have hsp : (-4 : ℤ).natAbs * ε ≤ (1 / 2) * rate / 2 := by
    change 4 * ε ≤ (1 / 2) * rate / 2
    have hh : 4 * ε ≤ rate / 4 := hspacing
    linarith only [hh]
  have hsu (y : Bp S) : ∑ z : Bp S, Real.exp (-((1 / 2) * rate / 2 * dB S y z)) ≤ c' := by
    rw [show (1 / 2) * rate / 2 = rate / 4 by ring]
    exact hsums y
  have h := BB_comp_on (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL hε₀
    (aB_up S) (aB_dn S) hnD hnD hb (by positivity) hrate
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hsp hsu h₁' h₂'
  intro f y
  simpa only [Function.comp_def, Module.End.mul_apply,
    show (4 : ℤ) + -4 = 0 by norm_num, show (-4 : ℤ).natAbs = 4 by norm_num,
    show (1 - 1 / 2 : ℝ) * rate = rate / 2 by ring] using h f y

end WalkLocal
end CoreLean

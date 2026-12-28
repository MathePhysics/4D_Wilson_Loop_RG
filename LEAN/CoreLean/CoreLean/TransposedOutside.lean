module

public import CoreLean.SBW45
public import CoreLean.TW19
public import CoreLean.SupW13
public import CoreLean.SFDiffPre
public import CoreLean.WideScale

@[expose] public section

/-! # `lem:transposed-walks`(iii): the part of the function outside `Ω_D`

BALABAN_CORE.tex, `lem:transposed-walks`(iii), on a wide Dirichlet domain. The identity `eq:transposed-laplacian` holds
for the functions which vanish off `Ω_D` (`transposed_laplacian_identity`), and `transposed_bound_iii` bounds the terms
at these. The remaining part `g` of a function `f`, which vanishes on `Ω_D`, enters `G'^T_ωΔ_𝐔f` only through the bonds
across the boundary of `Ω_D`: `F_□` reads its argument in `Ω_D` and on the support of `h_□` (`Fop_congr_input`), and at such
a site `x` the function `Δ_𝐔g` is a sum of the values of `g` at the neighbours of `x` outside `Ω_D`
(`lap_norm_le_neighbours`). The domain contains the sites within `5a₁` of `Ω_1`, so that these neighbours and `x` lie in the
layer of the scale `0`, where the blocks are single sites (`scale_zero_of_not_mem`). So the term is that of the part (ii) at a
bounded function (`transposed_bound_id`), and the factor `a_y` of that bound is at most `Le^{λd(y, p)}` at the points `p` of
the scale `0`, where `d(y, p) ≤ d_ω(y, p)` (`transposed_bound_outside`). The two parts together give the bound of the term at
every function (`transposed_bound_all`), with the constant `(1 + 16Le^{δ_{sf}L})B_w`.
* `lap_norm_le_neighbours`, `Fop_congr_input`, `walkT_congr_Fop`, `sum_shift_le`,
  `transposed_bound_outside`, `divKind_blk_domain_le`, `OutC`, `transposed_bound_all`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The Laplacian of a function which vanishes at `x`** is at `x` at most twice the sum of the norms at the neighbours. -/
lemma lap_norm_le_neighbours (V : Config N (SequenceAverages.N0 S))
    (hV : ∀ (bd : Bond (SequenceAverages.N0 S)) (Z : Mat), ‖Ad (V.val bd) Z‖ ≤ 2 * ‖Z‖) (g : Fine → Mat) (x : Fine)
    (hx : g x = 0) :
    ‖Lap 1 V g x‖ ≤ ∑ μ, (2 * ‖g (x + unit _ μ)‖ + 2 * ‖g (x - unit _ μ)‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  have h0 : ∀ u : (Mat)ˣ, Ad u (0 : Mat) = 0 := fun u => by simp [Ad]
  have hn : ∀ (u : (Mat)ˣ) (Z : Mat), Ad u (-Z) = -Ad u Z := fun u Z => by simp [Ad]
  have e1 : Dfw 1 V μ g (x - unit _ μ) = -g (x - unit _ μ) := by
    simp only [Dfw, sub_add_cancel, hx, h0, inv_one, one_smul, zero_sub]
  have e2 : Dfw 1 V μ g x = Ad (V.val ⟨x, μ, true⟩) (g (x + unit _ μ)) := by
    simp only [Dfw, hx, inv_one, one_smul, sub_zero]
    rfl
  have e : Dbw 1 V μ (Dfw 1 V μ g) x =
      -Ad (V.val ⟨x, μ, false⟩) (g (x - unit _ μ)) - Ad (V.val ⟨x, μ, true⟩) (g (x + unit _ μ)) := by
    unfold Dbw
    rw [e1, e2, hn, inv_one, one_smul]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, add_comm]
  exact add_le_add (hV _ _) (hV _ _)

variable {ΩD : Set (Tor (ellT S.L S.mT))}

omit [NeZero N] in
/-- The centre of the block of a site of the scale `0` is the site. -/
lemma eq_of_blk_scale_zero {x : Fine} {z : Bp S} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1)
    (h0 : S.toDomSeq.sc x = 0) : x = z.1 := by
  have h1 := dinf_lt_of_blk (S := S) hx
  rw [← sc_of_mem_blk S z.2 hx, h0, pow_zero] at h1
  have h2 : Blocks.dinf x z.1 < 1 := by exact_mod_cast h1
  exact eq_of_dinf_zero (S := S) (by omega)

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR ΩD)

/-- **`F_□` reads its argument in `Ω_D` and on the support of `h_□`.** -/
lemma Fop_congr_input (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) {k k' : Fine → Mat}
    (h : ∀ x, S.ef x ∈ ΩD → hWDir S hM hR hD q x ≠ 0 → k x = k' x) :
    Fop hme heM hD U q k = Fop hme heM hD U q k' := by
  have hP : piD (scalarCubeDir (S := S) hM hR hme heM hD q) (hCDir (N := N) S hM hR hD q k) =
      piD (scalarCubeDir (S := S) hM hR hme heM hD q) (hCDir (N := N) S hM hR hD q k') := by
    classical
    funext x
    rw [piD_apply, piD_apply]
    by_cases hx : x ∈ scalarCubeDir (S := S) hM hR hme heM hD q
    · have hxD : S.ef x ∈ ΩD := by
        unfold scalarCubeDir at hx
        split_ifs at hx with hq
        · exact hx.1
        · exact absurd hx (Set.notMem_empty _)
      rw [ite_eq_left hx, ite_eq_left hx]
      change (hWDir S hM hR hD q x : ℂ) • k x = (hWDir S hM hR hD q x : ℂ) • k' x
      by_cases h0 : hWDir S hM hR hD q x = 0
      · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
      · rw [h x hxD h0]
    · rw [ite_eq_right hx, ite_eq_right hx]
  change hCDir (N := N) S hM hR hD q (cinv _ _ (hCDir (N := N) S hM hR hD q k)) =
    hCDir (N := N) S hM hR hD q (cinv _ _ (hCDir (N := N) S hM hR hD q k'))
  rw [← cinv_P (piD_idem _) (hCDir (N := N) S hM hR hD q k), hP, cinv_P (piD_idem _)]

/-- **A transposed walk term reads its argument through `F_□`** of its last cube. -/
lemma walkT_congr_Fop (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) (l : List (Cube S hM hR))
    {k k' : Fine → Mat} (h : Fop hme heM hD U q k = Fop hme heM hD U q k') :
    scalarDirichletWalkTLinear hM hR hme heM hD U q l k = scalarDirichletWalkTLinear hM hR hme heM hD U q l k' := by
  rcases hl : l.reverse with _ | ⟨qn, m⟩
  · have hl0 : l = [] := List.reverse_eq_nil_iff.1 hl
    subst hl0
    rw [walkT_nil_eq hM hR hme heM hD, walkT_nil_eq hM hR hme heM hD]
    exact h
  · rw [walkT_cons_eq hM hR hme heM hD U q qn l m hl, walkT_cons_eq hM hR hme heM hD U q qn l m hl]
    exact congrArg (fun w => ((-1 : ℂ) ^ l.length) • scalarDirichletTransposeFactor hM hR hme heM hD U qn
      (WalksG.applyE (fun r w => scalarDirichletTransposeFactor hM hR hme heM hD U r w) m w)) h

omit [NeZero N] in
/-- **The sums over points of `𝐁` of a function of the neighbour** `z + v`: the shift costs `e^{rL}`, when it changes the
exponent by at most `L`. -/
lemma sum_shift_le (T : Finset (Bp S)) {r : ℝ} (hr : 0 ≤ r) {E Φ : Fine → ℝ} (hΦ : ∀ n, 0 ≤ Φ n) (v : Fine)
    (hv : ∀ n, E n ≤ E (n - v) + S.L) :
    ∑ z ∈ T, Real.exp (-(r * E z.1)) * Φ (z.1 + v) ≤ Real.exp (r * S.L) * ∑ n : Fine, Real.exp (-(r * E n)) * Φ n := by
  classical
  have h1 : ∑ z ∈ T, Real.exp (-(r * E z.1)) * Φ (z.1 + v) ≤ ∑ x : Fine, Real.exp (-(r * E x)) * Φ (x + v) := by
    rw [← Finset.sum_image (f := fun x : Fine => Real.exp (-(r * E x)) * Φ (x + v))
      (g := fun z : Bp S => z.1) fun a _ b _ h => Subtype.ext h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
      mul_nonneg (Real.exp_pos _).le (hΦ _)
  refine h1.trans ?_
  rw [← Equiv.sum_comp (Equiv.subRight v) fun x : Fine => Real.exp (-(r * E x)) * Φ (x + v), Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Equiv.subRight_apply, sub_add_cancel, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hΦ n)
  rw [← Real.exp_add]
  have h4 := mul_le_mul_of_nonneg_left (hv n) hr
  exact Real.exp_le_exp.2 (by linarith only [h4])

omit [NeZero N] in
/-- **The walk distance to `z'` is at most the walk distance to `z` plus the distance from `z` to `z'`.** -/
lemma RWalk.dist_le_add_dF {RW : ℕ} {hD : GridDirichlet S hM hR ΩD} (ω : RWalk hD RW) (y z z' : Fine) :
    ω.dist y z' ≤ ω.dist y z + S.dF z z' := by
  rw [ω.dist_eq, ω.dist_eq]
  have key : ∀ d ∈ ω.costs y z, sInf (ω.costs y z') - S.dF z z' ≤ d := by
    rintro d ⟨w, hw, rfl⟩
    have h1 : pathCost (S := S) y z' ω.cubes.length w ≤ pathCost (S := S) y z ω.cubes.length w + S.dF z z' := by
      unfold pathCost
      linarith only [S.dF_triangle (w (ω.cubes.length - 1)) z z']
    have h2 : sInf (ω.costs y z') ≤ pathCost (S := S) y z' ω.cubes.length w := csInf_le (ω.costs_bdd y z') ⟨w, hw, rfl⟩
    linarith only [h1, h2]
  have := le_csInf (ω.costs_nonempty y z) key
  linarith only [this]

open Classical in
/-- **The term at the part of a function outside `Ω_D`** (see the module documentation). -/
theorem transposed_bound_outside [Fact (S.IsWide ΩD)]
    (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {RW : ℕ}
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K c Kt Bw θ δ : ℝ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (hKt0 : 0 ≤ Kt)
    (hKt : scalarTransposeTerminalHolderCoeffId S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤ Kt)
    {ρ ε : ℝ} (hεdef : ε = Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hρdef : ρ = 7 / 8 * dsf0 S - 3 * ε)
    (hρε : 0 < ρ - ε) (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((ρ - ε) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδ0 : 0 ≤ δ) (hδσ : δ ≤ (ρ - ε) / 2) (hθ : B * c ≤ θ)
    (hPos : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
      (c * ((1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2)) ≤ Bw * θ)
    (hZero : (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) +
      ((B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) * S.L +
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
          (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
            257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
              Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))) * S.L) ≤ Bw)
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (hFr : ∀ z ∈ q :: l, ∃ V : Config N (SequenceAverages.N0 S),
      (∀ ν x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
        x + unit _ ν ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → U ν x = V ν x) ∧
      RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
      CubeFrame hM hR hme heM hD U α z)
    (hK1 : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (hW : ∀ z ∈ ptsB hM hR q, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1, ∀ Z : Mat,
      ‖Ad (Wf S U z.1 x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U z.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (g : Fine → Mat) (hg0 : ∀ x, S.ef x ∈ ΩD → g x = 0) (hgs : ∀ x, S.ef x ∉ ΩD → g x = s.2.1 x)
    (y : Bp S)
    (hy : y.1 ∈ enl (scalarWalkRev hD RW Fact.out q l hq hc).first.1
      ((scalarWalkRev hD RW Fact.out q l hq hc).first.2 + 4)) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
        scalarDirichletWalkTLinear hM hR hme heM hD U q l (Lap 1 U g), (0 : Form1 N (SequenceAverages.N0 S))) y ≤
      16 * S.L * Real.exp (dsf0 S * S.L) * Bw * θ ^ l.length *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S =>
          y'.1 ∈ enl (scalarWalkRev hD RW Fact.out q l hq hc).last.1
            ((scalarWalkRev hD RW Fact.out q l hq hc).last.2 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW Fact.out q l hq hc).dist y.1 y'.1)) *
            (divKind (N := N) (S := S) β).blk U s y' := by
  have hW2 : WideDom S (S.ef ⁻¹' ΩD) := Fact.out
  have hds := dsf0_pos S
  have ha0 := SequenceAverages.a0_pos S
  have ha0c : ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 ha0.ne')
  have hay := aB_pos S y
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM1 : 1 ≤ S.R * S.L ^ S.mM := Nat.mul_pos S.one_le_R (pow_pos S.Lpos _)
  have hε0 : 0 ≤ ε := hεdef ▸ div_nonneg (Real.log_nonneg hL1) S.RMS_pos.le
  obtain ⟨V, hUV, hData, -, -⟩ := hFr q List.mem_cons_self
  -- the source which `F_□` reads
  set k : Fine → Mat := fun x => if S.ef x ∈ ΩD ∧ hWDir S hM hR hD q x ≠ 0 then Lap 1 V g x else 0 with hk
  have hFk : Fop hme heM hD U q (Lap 1 U g) = Fop hme heM hD U q k := by
    have h1 : Fop hme heM hD U q (Lap 1 U g) = Fop hme heM hD U q (Lap 1 V g) := by
      change hCDir (N := N) S hM hR hD q (cinv _ _ (hCDir (N := N) S hM hR hD q (Lap 1 U g))) =
        hCDir (N := N) S hM hR hD q (cinv _ _ (hCDir (N := N) S hM hR hD q (Lap 1 V g)))
      rw [cutoff_lap_local hD hM₃ q U V g hUV]
    rw [h1]
    exact Fop_congr_input hme heM hD U q fun x hx h0 => by rw [hk]; exact (ite_eq_left ⟨hx, h0⟩).symm
  -- the norms at the neighbours
  set Φ : Fine → ℝ := fun n => if S.ef n ∉ ΩD ∧ n ∈ detB S.toDomSeq ∧ n ∈ enl q (0 + 4) then 2 * ‖g n‖ else 0 with hΦd
  have hΦ0 : ∀ n, 0 ≤ Φ n := fun n => by
    rw [hΦd]; dsimp only; split_ifs
    · positivity
    · exact le_rfl
  have hnb : ∀ {x n : Fine}, hWDir S hM hR hD q x ≠ 0 → Blocks.dinf n x ≤ 1 → 2 * ‖g n‖ ≤ Φ n := fun {x n} h0 hd => by
    by_cases hn : S.ef n ∈ ΩD
    · rw [hg0 n hn, norm_zero, mul_zero]; exact hΦ0 n
    · have hs0 := scale_zero_of_not_mem hW2 hn (x := n) (by rw [dinf_self'' S]; omega)
      have hbn : n = bc S.toDomSeq n := eq_of_blk_scale_zero (z := bcB S n) (mem_blockOf_bcB n) hs0
      have hB : n ∈ detB S.toDomSeq := by rw [hbn]; exact bc_mem_detB S n
      have h4 : n ∈ enl q (0 + 4) := by
        have h := bc_nbr_mem_enl4 hD hq h0 hd
        rw [← hbn] at h
        simpa using h
      rw [hΦd]; exact (ite_eq_left ⟨hn, hB, h4⟩).ge
  -- the block norms of the source
  have hkz : ∀ z : Bp S, (sourceKind (N := N) (S := S)).blk U ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹ • k) z ≤
      (SequenceAverages.a0 S ^ 2)⁻¹ * ∑ μ, (Φ (z.1 + unit _ μ) + Φ (z.1 - unit _ μ)) := fun z => by
    have hY : 0 ≤ ∑ μ, (Φ (z.1 + unit _ μ) + Φ (z.1 - unit _ μ)) :=
      Finset.sum_nonneg fun μ _ => add_nonneg (hΦ0 _) (hΦ0 _)
    refine supSet_le _ _ (mul_nonneg (by positivity) hY) fun x hx => ?_
    have hn : ‖(((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹‖ = (SequenceAverages.a0 S ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    rw [pi_norm_const, Pi.smul_apply, norm_smul, hn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    by_cases hx1 : S.ef x ∈ ΩD ∧ hWDir S hM hR hD q x ≠ 0
    · have hkx : k x = Lap 1 V g x := ite_eq_left hx1
      have hL := lap_norm_le_neighbours V hData.bond g x (hg0 x hx1.1)
      by_cases hall : ∀ μ, g (x + unit _ μ) = 0 ∧ g (x - unit _ μ) = 0
      · rw [hkx]
        refine hL.trans ((le_of_eq ?_).trans hY)
        exact Finset.sum_eq_zero fun μ _ => by rw [(hall μ).1, (hall μ).2, norm_zero, mul_zero, add_zero]
      · push Not at hall
        obtain ⟨μ, hμ⟩ := hall
        have hs0 : S.toDomSeq.sc x = 0 := by
          by_cases h1 : g (x + unit _ μ) = 0
          · exact scale_zero_of_not_mem hW2 (fun h => hμ h1 (hg0 _ h)) (dinf_sub_unit x μ)
          · exact scale_zero_of_not_mem hW2 (fun h => h1 (hg0 _ h)) (dinf_add_unit x μ)
        rw [hkx, ← eq_of_blk_scale_zero hx hs0]
        exact hL.trans (Finset.sum_le_sum fun μ _ =>
          add_le_add (hnb hx1.2 (dinf_add_unit x μ)) (hnb hx1.2 (dinf_sub_unit x μ)))
    · have hkx : k x = 0 := ite_eq_right hx1
      rw [hkx, norm_zero]
      exact hY
  -- the bound of the part (ii) at the rate `δ + λ`
  have hcv := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
  have e7 := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
  have e8 := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
  have hc0 : 0 ≤ c := (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le).trans (hsum y)
  have hKo : 0 ≤ B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B) := by positivity
  set X := max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hrate : 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) = ρ + ε := by
    rw [hρdef, ← hεdef]; ring
  have hPos2 : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) * (c * X) ≤ Bw * θ := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) hKo) hPos
    have h1 : X ≤ 1 + B + 4 * X := by linarith only [hX0, hB]
    exact h1.trans (le_mul_of_one_le_right (hX0.trans h1) (one_le_pow₀ hL1))
  set Zt := X * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
      (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
        257 * (X * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)))) with hZt
  have hZt0 : 0 ≤ Zt := by positivity
  have hZero2 : Zt ≤ Bw := by
    refine le_trans ?_ hZero
    have h1 : 0 ≤ 2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM) := by
      have := three_le_Cpu S.L
      positivity
    have h2 : 0 ≤ (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) * S.L :=
      mul_nonneg hKo (by positivity)
    have h3 : Zt ≤ 4 * Zt * S.L :=
      (by linarith only [hZt0] : Zt ≤ 4 * Zt).trans (le_mul_of_one_le_right (by positivity) hL1)
    linarith only [h1, h2, h3]
  have hBw0 : 0 ≤ Bw := hZt0.trans hZero2
  have hθ0 : 0 ≤ θ := (mul_nonneg hB hc0).trans hθ
  have hδε : 0 ≤ δ + ε := add_nonneg hδ0 hε0
  have hii := transposed_bound_id hM hR hme heM hD hLT hRM3 U hM₃ hm he hR₀ (RW := RW) hC₁ hLip hC₂ hSecond hβ₀ hβ₁
    (Bw := Bw) (θ := θ) (δ := δ + ε) hB hCoef hK0 hK hKt0 hKt (by rw [hrate]; linarith only [hρε, hε0])
    (fun x => le_trans (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right (by rw [hrate]; linarith only [hε0]) (S.dF_nonneg _ _)))) (hsum x))
    hδε (by rw [hrate]; linarith only [hδσ]) hθ hPos2 hZero2 q l hq hc hFr
    ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹ • k) y hy
  have hop : ((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 •
          scalarDirichletWalkTLinear hM hR hme heM hD U q l)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹ • k) =
      ((0 : Form2 N (SequenceAverages.N0 S)), scalarDirichletWalkTLinear hM hR hme heM hD U q l (Lap 1 U g),
        (0 : Form1 N (SequenceAverages.N0 S))) := by
    rw [walkT_congr_Fop hme heM hD U q l hFk]
    change ((0 : Form2 N (SequenceAverages.N0 S)), (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 •
      scalarDirichletWalkTLinear hM hR hme heM hD U q l ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹ • k),
        (0 : Form1 N (SequenceAverages.N0 S))) = _
    rw [map_smul, smul_smul, mul_inv_cancel₀ ha0c, one_smul]
  rw [hop] at hii
  refine hii.trans ?_
  rw [rev_last Fact.out hq hc, zpow_one]
  change Bw * θ ^ l.length * (SequenceAverages.a0 S * aB S y) * _ ≤ _
  set ω := scalarWalkRev hD RW Fact.out q l hq hc with hω
  set Fq := Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)) with hFq
  set r := δ + ε with hr
  have hrd : r ≤ dsf0 S := by linarith only [hr, hδσ, hρdef, hε0, hds]
  -- the sum over the neighbours
  set T := ∑ n : Fine, Real.exp (-(r * ω.dist y.1 n)) * Φ n with hT
  have hsh : ∀ v : Fine, (∀ n, S.dF (n - v) n ≤ S.L) →
      ∑ z ∈ Fq, Real.exp (-(r * ω.dist y.1 z.1)) * Φ (z.1 + v) ≤ Real.exp (r * S.L) * T := fun v hv =>
    sum_shift_le Fq hδε (E := fun n => ω.dist y.1 n) hΦ0 v fun n =>
      (ω.dist_le_add_dF y.1 (n - v) n).trans (add_le_add_right (hv n) _)
  have hsumT : ∑ z ∈ Fq, Real.exp (-(r * ω.dist y.1 z.1)) *
        (sourceKind (N := N) (S := S)).blk U ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹ • k) z ≤
      (SequenceAverages.a0 S ^ 2)⁻¹ * (8 * Real.exp (r * S.L) * T) := by
    calc ∑ z ∈ Fq, Real.exp (-(r * ω.dist y.1 z.1)) *
          (sourceKind (N := N) (S := S)).blk U ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)⁻¹ • k) z
        ≤ ∑ z ∈ Fq, (SequenceAverages.a0 S ^ 2)⁻¹ * ∑ μ, (Real.exp (-(r * ω.dist y.1 z.1)) * Φ (z.1 + unit _ μ) +
            Real.exp (-(r * ω.dist y.1 z.1)) * Φ (z.1 + -unit _ μ)) := by
          refine Finset.sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left (hkz z) (Real.exp_pos _).le).trans (le_of_eq ?_)
          rw [mul_left_comm, Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun μ _ => by rw [mul_add, sub_eq_add_neg])
      _ = (SequenceAverages.a0 S ^ 2)⁻¹ * ∑ μ, (∑ z ∈ Fq, Real.exp (-(r * ω.dist y.1 z.1)) * Φ (z.1 + unit _ μ) +
            ∑ z ∈ Fq, Real.exp (-(r * ω.dist y.1 z.1)) * Φ (z.1 + -unit _ μ)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          exact congrArg _ (Finset.sum_congr rfl fun μ _ => Finset.sum_add_distrib)
      _ ≤ (SequenceAverages.a0 S ^ 2)⁻¹ * ∑ _μ : Fin 4, (Real.exp (r * S.L) * T + Real.exp (r * S.L) * T) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => add_le_add
            (hsh _ fun n => by rw [S.dF_comm]; exact (dF_unit_le S hRM1 n μ).2)
            (hsh _ fun n => by rw [sub_neg_eq_add, S.dF_comm]; exact (dF_unit_le S hRM1 n μ).1)) (by positivity)
      _ = (SequenceAverages.a0 S ^ 2)⁻¹ * (8 * Real.exp (r * S.L) * T) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  -- the comparison with the block norms
  set R := ∑ p ∈ Fq, Real.exp (-(δ * ω.dist y.1 p.1)) * (divKind (N := N) (S := S) β).blk U s p with hRdef
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (divKind_blk_nonneg β U s p)
  have hTle : (SequenceAverages.a0 S)⁻¹ * aB S y * T ≤ 2 * S.L * R := by
    have hTF : T = ∑ p ∈ Fq, Real.exp (-(r * ω.dist y.1 p.1)) * Φ p.1 := by
      have hTB : T = ∑ p : Bp S, Real.exp (-(r * ω.dist y.1 p.1)) * Φ p.1 := by
        rw [hT, Finset.sum_coe_sort (detB S.toDomSeq) fun n : Fine => Real.exp (-(r * ω.dist y.1 n)) * Φ n]
        refine (Finset.sum_subset (Finset.subset_univ _) fun n _ hn => ?_).symm
        have h0 : Φ n = 0 := ite_eq_right fun h => hn h.2.1
        rw [h0, mul_zero]
      rw [hTB]
      refine (Finset.sum_filter_of_ne fun p _ hp => ?_).symm
      by_contra h4
      have h0 : Φ p.1 = 0 := ite_eq_right fun h => h4 h.2.2
      exact hp (by rw [h0, mul_zero])
    rw [hTF, hRdef, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hb := divKind_blk_nonneg β U s p
    by_cases hc1 : S.ef p.1 ∉ ΩD ∧ p.1 ∈ detB S.toDomSeq ∧ p.1 ∈ enl q (0 + 4)
    · have hΦp : Φ p.1 = 2 * ‖g p.1‖ := ite_eq_left hc1
      have hs0 := scale_zero_of_not_mem hW2 hc1.1 (x := p.1) (by rw [dinf_self'' S]; omega)
      have hap : aB S p = 1 := by unfold aB; rw [hs0, pow_zero]
      have hself : p.1 ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 := by
        have h := mem_blockOf_bcB (S := S) p.1
        have hbb : bcB S p.1 = p := Subtype.ext (bc_of_detB S p.2)
        rwa [hbb] at h
      have h1 : ‖g p.1‖ ≤ SequenceAverages.a0 S * (divKind (N := N) (S := S) β).blk U s p := by
        have h2 := (norm_le_nrmB s.2.1 p hself).trans (nrmB_le_divKind' β U s p)
        rwa [hap, mul_one, ← hgs p.1 hc1.1] at h2
      have h2 : aB S y ≤ S.L * Real.exp (ε * ω.dist y.1 p.1) := by
        have h := (pow_sc_le_dF S p.1 y.1).1
        rw [hs0, pow_zero, mul_one, S.dF_comm p.1 y.1, ← hεdef] at h
        exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (dF_le_dist ω y.1 p.1) hε0))
          (Nat.cast_nonneg _))
      have hexp : Real.exp (ε * ω.dist y.1 p.1) * Real.exp (-(r * ω.dist y.1 p.1)) = Real.exp (-(δ * ω.dist y.1 p.1)) := by
        rw [← Real.exp_add, hr]; ring_nf
      rw [hΦp]
      calc (SequenceAverages.a0 S)⁻¹ * aB S y * (Real.exp (-(r * ω.dist y.1 p.1)) * (2 * ‖g p.1‖))
          ≤ (SequenceAverages.a0 S)⁻¹ * (S.L * Real.exp (ε * ω.dist y.1 p.1)) * (Real.exp (-(r * ω.dist y.1 p.1)) *
              (2 * (SequenceAverages.a0 S * (divKind (N := N) (S := S) β).blk U s p))) := by gcongr
        _ = 2 * S.L * ((Real.exp (ε * ω.dist y.1 p.1) * Real.exp (-(r * ω.dist y.1 p.1))) *
              (divKind (N := N) (S := S) β).blk U s p) := by field_simp
        _ = _ := by rw [hexp]
    · have h0 : Φ p.1 = 0 := ite_eq_right hc1
      rw [h0, mul_zero, mul_zero]
      exact mul_nonneg (mul_nonneg two_pos.le (Nat.cast_nonneg _)) (mul_nonneg (Real.exp_pos _).le hb)
  have hP0 : 0 ≤ Bw * θ ^ l.length := mul_nonneg hBw0 (pow_nonneg hθ0 _)
  have hEr : Real.exp (r * S.L) ≤ Real.exp (dsf0 S * S.L) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hrd (Nat.cast_nonneg _))
  calc Bw * θ ^ l.length * (SequenceAverages.a0 S * aB S y) * _
      ≤ Bw * θ ^ l.length * (SequenceAverages.a0 S * aB S y) *
          ((SequenceAverages.a0 S ^ 2)⁻¹ * (8 * Real.exp (r * S.L) * T)) :=
        mul_le_mul_of_nonneg_left hsumT (mul_nonneg hP0 (mul_nonneg ha0.le hay.le))
    _ = Bw * θ ^ l.length * (8 * Real.exp (r * S.L)) * ((SequenceAverages.a0 S)⁻¹ * aB S y * T) := by field_simp
    _ ≤ Bw * θ ^ l.length * (8 * Real.exp (r * S.L)) * (2 * S.L * R) :=
        mul_le_mul_of_nonneg_left hTle (mul_nonneg hP0 (by positivity))
    _ = Bw * θ ^ l.length * (16 * S.L * R) * Real.exp (r * S.L) := by ring
    _ ≤ Bw * θ ^ l.length * (16 * S.L * R) * Real.exp (dsf0 S * S.L) :=
        mul_le_mul_of_nonneg_left hEr (mul_nonneg hP0 (by positivity))
    _ = _ := by ring

/-- **The block norm of a source whose `0`-form is cut off to `Ω_D`** is at most that of the source: a block `Δ̃(y)` which is
not contained in the wide domain is a single site. -/
lemma divKind_blk_domain_le [Fact (S.IsWide ΩD)] (hRM : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (β : ℝ)
    (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) (y : Bp S) :
    (divKind (N := N) (S := S) β).blk U (s.1, piD (S.ef ⁻¹' ΩD) s.2.1, s.2.2) y ≤
      (divKind (N := N) (S := S) β).blk U s y := by
  have hW : WideDom S (S.ef ⁻¹' ΩD) := Fact.out
  have hay := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  suffices h : supSet (fun _ : Unit => piD (S.ef ⁻¹' ΩD) s.2.1) (blockTilde y) +
      localHolder U β (fun _ : Unit => piD (S.ef ⁻¹' ΩD) s.2.1) y ≤
      supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y by
    change _ + _ * (_ + _ + _ + _) ≤ _ + _ * (_ + _ + _ + _)
    have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hay.le)
    dsimp only
    linarith only [h1]
  by_cases hsub : ∀ x ∈ blockTilde y, S.ef x ∈ ΩD
  · have e : ∀ x ∈ blockTilde y, piD (S.ef ⁻¹' ΩD) s.2.1 x = s.2.1 x := fun x hx => by
      rw [piD_apply]; exact ite_eq_left (hsub x hx)
    refine add_le_add (supSet_congr1 (F := fun _ : Unit => piD (S.ef ⁻¹' ΩD) s.2.1) (F' := fun _ : Unit => s.2.1) e).le
      (le_of_eq ?_)
    unfold localHolder
    refine congrArg sSup (Set.ext fun t => ⟨?_, ?_⟩)
    · rintro ⟨j, x, x', γ, hx, hx', hne, hγ, rfl⟩
      exact ⟨j, x, x', γ, hx, hx', hne, hγ, by dsimp only; rw [e x hx, e x' hx']⟩
    · rintro ⟨j, x, x', γ, hx, hx', hne, hγ, rfl⟩
      exact ⟨j, x, x', γ, hx, hx', hne, hγ, by dsimp only; rw [e x hx, e x' hx']⟩
  · push Not at hsub
    obtain ⟨n, hn, hnD⟩ := hsub
    have hn' : Blocks.dinf n y.1 < S.L ^ S.toDomSeq.sc y.1 := hn
    have hy0 : S.toDomSeq.sc y.1 = 0 := by
      by_contra h0
      by_cases h1 : S.toDomSeq.sc y.1 = 1
      · refine hnD (hW n y.1 ((S.toDomSeq.mem_iff y.1 1).2 h1.ge) ?_)
        rw [h1, pow_one] at hn'
        omega
      · -- the scales of near sites differ by at most one
        have hL1 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
        have hle := (S.tilde_scale (by linarith only [hRM, hL1]) (y' := y.1) (x := n) (by exact_mod_cast hn')).1
        rw [scale_zero_of_not_mem hW hnD (x := n) (by rw [dinf_self'' S]; omega)] at hle
        omega
    have hset : blockTilde y = {y.1} := Set.ext fun x => ⟨fun hx => by
        have hx' : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := hx
        rw [hy0, pow_zero] at hx'
        exact eq_of_dinf_zero (S := S) (by omega), fun hx => by
        rw [Set.mem_singleton_iff.1 hx]
        show Blocks.dinf y.1 y.1 < _
        rw [dinf_self'' S]; exact pow_pos S.Lpos _⟩
    have hny : n = y.1 := by rw [hset] at hn; exact hn
    have e : ∀ x ∈ blockTilde y, piD (S.ef ⁻¹' ΩD) s.2.1 x = 0 := fun x hx => by
      rw [hset] at hx
      rw [piD_apply, Set.mem_singleton_iff.1 hx, ← hny]; exact ite_eq_right hnD
    have h1 : supSet (fun _ : Unit => piD (S.ef ⁻¹' ΩD) s.2.1) (blockTilde y) ≤ 0 :=
      (supSet_congr1 (F := fun _ : Unit => piD (S.ef ⁻¹' ΩD) s.2.1) (F' := fun _ _ => 0) e).le.trans (supSet_zero _)
    have h2 : localHolder U β (fun _ : Unit => piD (S.ef ⁻¹' ΩD) s.2.1) y ≤ 0 :=
      Real.sSup_nonpos (by
        rintro t ⟨k, x, x', γ, hx, hx', -, -, rfl⟩
        dsimp only; rw [e x hx, e x' hx']; simp [Ad])
    linarith only [h1, h2, supSet_nonneg' (fun _ : Unit => s.2.1) (blockTilde y),
      localHolder_nonneg U β (fun _ : Unit => s.2.1) y]

/-- The factor of the constant of the bound (iii) for the part outside the domain: `1 + 16Le^{δ_{sf}L}`. -/
noncomputable def OutC (S : SeqDom) : ℝ := 1 + 16 * S.L * Real.exp (dsf0 S * S.L)

lemma OutC_nonneg (S : SeqDom) : 0 ≤ OutC S := by unfold OutC; positivity

lemma OutC_congr {S S' : SeqDom} (h : S.L = S'.L) : OutC S = OutC S' := by
  unfold OutC; rw [dsf0_congr h, h]

open Classical in
/-- **(W1) of `lem:transposed-walks`(iii): the bound at every function**, on a wide domain. -/
theorem transposed_bound_all [Fact (S.IsWide ΩD)]
    (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {RW : ℕ}
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K c Kt Bw θ δ : ℝ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (hKt0 : 0 ≤ Kt)
    (hKt : scalarTransposeTerminalHolderCoeffId S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤ Kt)
    {ρ ε : ℝ} (hεdef : ε = Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hρdef : ρ = 7 / 8 * dsf0 S - 3 * ε)
    (hρε : 0 < ρ - ε) (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((ρ - ε) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδ0 : 0 ≤ δ) (hδσ : δ ≤ (ρ - ε) / 2) (hθ : B * c ≤ θ)
    (hPos : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
      (c * ((1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2)) ≤ Bw * θ)
    (hZero : (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) +
      ((B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) * S.L +
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
          (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
            257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
              Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))) * S.L) ≤ Bw)
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (hFr : ∀ z ∈ q :: l, ∃ V : Config N (SequenceAverages.N0 S),
      (∀ ν x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
        x + unit _ ν ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → U ν x = V ν x) ∧
      RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
      CubeFrame hM hR hme heM hD U α z)
    (hK1 : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (hW : ∀ z ∈ ptsB hM hR q, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1, ∀ Z : Mat,
      ‖Ad (Wf S U z.1 x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U z.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (y : Bp S)
    (hy : y.1 ∈ enl (scalarWalkRev hD RW Fact.out q l hq hc).first.1
      ((scalarWalkRev hD RW Fact.out q l hq hc).first.2 + 4)) :
    (divKind (N := N) (S := S) β).blk U ((((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        (((LinearMap.toContinuousLinearMap (scalarDirichletWalkTLinear hM hR hme heM hD U q l)).comp
          (LinearMap.toContinuousLinearMap (LapM U))).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))).comp
        (ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _)) s) y ≤
      OutC S * Bw * θ ^ l.length * WalkLocal.vectorBlockSpacing S y.1 ^ (0 : ℤ) *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S =>
          y'.1 ∈ enl (scalarWalkRev hD RW Fact.out q l hq hc).last.1
            ((scalarWalkRev hD RW Fact.out q l hq hc).last.2 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW Fact.out q l hq hc).dist y.1 y'.1)) *
            (divKind (N := N) (S := S) β).blk U s y' := by
  set s' : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) :=
    (s.1, piD (S.ef ⁻¹' ΩD) s.2.1, s.2.2) with hs'
  set g : Fine → Mat := s.2.1 - piD (S.ef ⁻¹' ΩD) s.2.1 with hg
  have hin := transposed_bound_iii hM hR hme heM hD hLT hRM3 U hM₃ hm he hR₀ (RW := RW) hC₁ hLip hC₂ hSecond hβ₀ hβ₁ hB
    hCoef hK0 hK hKt0 hKt hεdef hρdef hρε hsum hδ0 hδσ hθ hPos hZero q l hq hc hFr hK1 hW s' (piD_idem _ _) y hy
  have hout := transposed_bound_outside hme heM hD hLT hRM3 U hM₃ hm he hR₀ (RW := RW) hC₁ hLip hC₂ hSecond hβ₀ hβ₁ hB
    hCoef hK0 hK hKt0 hKt hεdef hρdef hρε hsum hδ0 hδσ hθ hPos hZero q l hq hc hFr hK1 hW s g
    (fun x hx => by rw [hg, Pi.sub_apply, piD_apply]; exact (congrArg _ (ite_eq_left hx)).trans (sub_self _))
    (fun x hx => by rw [hg, Pi.sub_apply, piD_apply]; exact (congrArg _ (ite_eq_right hx)).trans (sub_zero _)) y hy
  rw [iii_apply, zpow_zero, mul_one] at hin ⊢
  have hsplit : scalarDirichletWalkTLinear hM hR hme heM hD U q l (LapM U s.2.1) =
      scalarDirichletWalkTLinear hM hR hme heM hD U q l (LapM U s'.2.1) +
        scalarDirichletWalkTLinear hM hR hme heM hD U q l (LapM U g) := by
    rw [← map_add, ← map_add, hg, hs', add_sub_cancel]
  have hRM4 : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    refine le_trans ?_ hRM3
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h3 : (S.L : ℝ) ≤ (S.L : ℝ) ^ 3 := le_self_pow₀ hL1 (by norm_num)
    linarith only [h3, hL1]
  have hc0 : 0 ≤ c := (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le).trans (hsum y)
  have hBw0 : 0 ≤ Bw := by
    refine le_trans ?_ hZero
    have := three_le_Cpu S.L
    have := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
    have := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    have := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    positivity
  have hP0 : 0 ≤ Bw * θ ^ l.length := mul_nonneg hBw0 (pow_nonneg ((mul_nonneg hB hc0).trans hθ) _)
  change (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)),
      scalarDirichletWalkTLinear hM hR hme heM hD U q l (LapM U s.2.1), (0 : Form1 N (SequenceAverages.N0 S))) y ≤ _
  rw [hsplit]
  refine (divKind_psi_add_le β U _ _ y).trans ((add_le_add (hin.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (divKind_blk_domain_le hRM4 β U s p) (Real.exp_pos _).le)
    hP0)) hout).trans (le_of_eq ?_))
  unfold OutC
  ring

end CoreLean.WalkFamilies

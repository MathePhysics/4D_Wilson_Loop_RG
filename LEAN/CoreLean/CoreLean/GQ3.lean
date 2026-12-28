module

public import CoreLean.GQ2
public import CoreLean.SBW43

@[expose] public section

/-! # `lem:g-walks`: (W2) and the family of `𝒬¹_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the terms are holomorphic and covariant at the
admissible pairs. `𝒬¹_□ = Q'^*χ_□C_□χ`: `χ` and `χ_□` are multiplications by real functions independent of the
configuration, `C_□` is analytic along the moves (`localInv_analyticAt`) and covariant (`localInv_gauge`), and the value
of `Q'^*μ` at a site `x` is the inverse transport of `μ(y(x))`, which vanishes for every configuration where
`χ_□(y(x)) = 0`; otherwise `y(x) ∈ □̃⁴`, where the cone condition holds (`qgood_pts_of_cone`). The family follows from
`one_cube_family` with the radius `0`, as for `𝒬_□` (`Q1_family`).
* `chi_mem_enl4`, `hmulL_gauge`, `gwQ1_analyticAt`, `gwQ1_gauge`, `gwQ1_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **Multiplication by a real function is covariant.** -/
lemma hmulL_gauge {n : ℕ} [NeZero n] (h : Site n → ℝ) (u : Site n → GLN) (f : Site n → Mat) :
    hmulL h (fun x => Ad (u x) (f x)) = fun x => Ad (u x) (hmulL h f x) := by
  funext x
  change ((h x : ℝ) : ℂ) • Ad (u x) (f x) = Ad (u x) (((h x : ℝ) : ℂ) • f x)
  rw [Ad_smul]

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)

omit [NeZero N] in
/-- **`χ_□ ≠ 0` only in `□̃⁴`.** -/
lemma chi_mem_enl4 {q : Cube S hM hR} {x : Fine} (h : chiC hM hR (q := q) x ≠ 0) : x ∈ enl q 4 := by
  have := chiC_near hM hR (q := q) _ h
  have hs := sM_pos (S := S) q.1
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast; linarith

lemma gwQ1_val {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (f : Fine → Mat) (x : Fine) :
    gwQ1 hme heM hD hG U q f x = Ad (Wf S U (bc S.toDomSeq x) x)⁻¹
      (((chiC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ) •
        blockDirichletLocalInv hM hR hme heM hD hG U q (hmulL (inC hM hR (q := q)) f) (bc S.toDomSeq x)) := by
  change Qsd S U (gwQ1A hme heM hD hG U q f) x = _
  rw [Qsd_val]
  rfl

/-- **`𝒬¹_□` is analytic along the moves** at a quadruple with the cone conditions near `□` and the two compressed
kernels of the local sequence invertible. -/
theorem gwQ1_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hQG : ConeHyp q (Quad.move U v).U)
    (hKF : IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat))
        (Quad.move U v).U 1)))
    (hKM : IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
        (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
        (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U)
        (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U))))
    (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => gwQ1 hme heM hD hG (Quad.move U v').U q f) v := by
  classical
  have hC := localInv_analyticAt hme heM hD hG hq he hmM U v hQG hKF hKM (hmulL (inC hM hR (q := q)) f)
  refine SFBounds.pi_analyticAt fun x => ?_
  simp only [gwQ1_val]
  by_cases h0 : chiC hM hR (q := q) (bc S.toDomSeq x) = 0
  · have : ∀ v', Ad (Wf S (Quad.move U v').U (bc S.toDomSeq x) x)⁻¹
        (((chiC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ) •
          blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q (hmulL (inC hM hR (q := q)) f)
            (bc S.toDomSeq x)) = 0 := fun v' => by rw [h0]; simp [Ad]
    simp only [this]
    exact analyticAt_const
  · have h4 := chi_mem_enl4 h0
    have hQ := qgood_pts_of_cone hD hq hQG (SFBounds.bc_mem_detB S x) h4
    have hg : AnalyticAt ℂ (fun v' => ((chiC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ) •
        blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q (hmulL (inC hM hR (q := q)) f)
          (bc S.toDomSeq x)) v :=
      (analyticAt_const (v := ((chiC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ))).smul
        (analyticAt_pi_iff.1 hC (bc S.toDomSeq x))
    exact Ad_inv_apply_analyticAt (W := fun v' => Wf S (Quad.move U v').U (bc S.toDomSeq x) x)
      (fun Z => Ad_Wf_analyticAt (fun v' => (Quad.move U v').U) (move_val_analyticAt U v) hnn
        (SFBounds.bc_mem_detB S x) (mem_blockOf_bcB x) hQ Z) hg

include hme heM in
/-- **`𝒬¹_□` is covariant** under the cone conditions near `□` at both configurations. -/
lemma gwQ1_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    gwQ1 hme heM hD hG (U.gauge u) q (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (gwQ1 hme heM hD hG U q f x) := by
  classical
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  have hA : gwQ1A hme heM hD hG (U.gauge u) q (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (gwQ1A hme heM hD hG U q f x) := by
    unfold gwQ1A
    simp only [Module.End.mul_apply]
    rw [hmulL_gauge, localInv_gauge hme heM hD hG hq he hn2 U u huG hQU hQV]
    exact hmulL_gauge _ u _
  set g := gwQ1A hme heM hD hG U q f with hgd
  change Qsd S (U.gauge u) (gwQ1A hme heM hD hG (U.gauge u) q (fun x => Ad (u x) (f x))) = fun x => Ad (u x) (Qsd S U g x)
  rw [hA]
  funext x
  by_cases h0 : chiC hM hR (q := q) (bc S.toDomSeq x) = 0
  · have hz : g (bc S.toDomSeq x) = 0 := by
      simp only [hgd]
      change ((chiC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ) • (_ : Mat) = 0
      rw [h0]; simp
    have h1 : Qsd S (U.gauge u) (fun z => Ad (u z) (g z)) x = 0 := by
      rw [Qsd_val]
      show Ad (Wf S (U.gauge u) (bc S.toDomSeq x) x)⁻¹ (Ad (u (bc S.toDomSeq x)) (g (bc S.toDomSeq x))) = 0
      rw [hz]; simp [Ad]
    have h2 : Qsd S U g x = 0 := by
      rw [Qsd_val, hz]; simp [Ad]
    rw [h1, h2]; simp [Ad]
  · have h4 := chi_mem_enl4 h0
    exact Qsd_cov_at hnn U u g x (qgood_pts_of_cone hD hq hQU (SFBounds.bc_mem_detB S x) h4)
      (qgood_pts_of_cone hD hq hQV (SFBounds.bc_mem_detB S x) h4)

open scoped Classical in
/-- **The family of `𝒬¹_□ = Q'^*χ_□C_□χ`** with the radius `0`, data → sources. -/
theorem gwQ1_family (G : GaugeGroup N) (hG : G.LieInput) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (RW : ℕ) {cw c b θ : ℝ} (hcw : cw ≤ c)
    (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (gwQ1 hme heM hD hG U q) (enl q 4) b (-4) θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 0)]) ∧
      IsWalkFamily G pointDataKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) b (-4) θ ω (fun _ => b)
        (fun q => oneCubeT (hD := hD) (fun q _ U => gwQ1 hme heM hD hG U q) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeT (hD := hD) (fun q _ U => gwQ1 hme heM hD hG U q) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeT (hD := hD) (fun q _ U => gwQ1 hme heM hD hG U q) q Φ) := by
  refine one_cube_family G 0 (Nat.zero_le _) pointDataKind sourceKind cw b (-4) θ hb hθ
    (pointData_nonneg) (fun _ _ => rfl) (fun _ _ => rfl)
    (hb_zero _ _ source_zero pointData_nonneg hb (-4) θ) _ ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwQ1_loc hme heM hD hG hq he hnn (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨hQG, hKF, hKM, -⟩ := hIn q hq _ α α₁ hα hα₁ hc hs
    exact gwQ1_analyticAt hme heM hD hG hq he (cubeT_mM hme heM hD hq hm2) hnn U v hQG hKF hKM f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    exact gwQ1_gauge hme heM hD hG hq he hnn Φ.U u hu (hIn q hq _ α α₁ hα hα₁ hc hs).1
      (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1 f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

end WalkFamilies
end CoreLean

end

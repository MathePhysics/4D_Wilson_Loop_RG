module

public import CoreLean.GA4
public import CoreLean.SBW43

@[expose] public section

/-! # `lem:g-walks`: (W2) and the family of `𝒜_{□,κ}`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): the terms are holomorphic and covariant at the
admissible pairs. `𝒜_{□,κ} = D_κπG_qQ'^*χ`: `χ` is the multiplication by a real function, the value of `Q'^*χf` at a
site `x` is the inverse transport of `(χf)(y(x))`, which vanishes unless `y(x) ∈ □ ⊆ □̃⁴`, where the cone condition holds
(`qgood_pts_of_cone`); `G'_□` is analytic along the moves (`cubeGp'_analyticAt`) and covariant (`cubeGp'_gauge`); `π`
is linear and commutes with `Ad_u` for `u` in `G^c` (`proj_Ad`); `D_κ` is analytic in the links and in its argument
(`Dfw_analyticAt_of_links`) and covariant (`Dfw_gauge_at`). The family follows from `one_cube_family` with the radius
`2` (the block bound holds in `□̃⁶ = □̃^{2+4}`).
* `Qsd_inC_analyticAt`, `Qsd_inC_gauge`, `gwA_analyticAt`, `gwA_gauge`, `gwA_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)
local notation "Mv" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- `χ ≠ 0` only in `□̃⁴`. -/
lemma inC_mem_enl4 {q : Cube S hM hR} {z : Fine} (h : inC hM hR (q := q) z ≠ 0) : z ∈ enl q 4 := by
  have := inC_ne hM hR h
  have hs := sM_pos (S := S) q.1
  show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast; linarith

/-- **`Q'^*χf` is analytic along the moves** under the cone conditions near `□`. -/
lemma Qsd_inC_analyticAt {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U) (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => Qsd S (Quad.move U v').U (hmulL (inC hM hR (q := q)) f)) v := by
  refine SFBounds.pi_analyticAt fun x => ?_
  simp only [Qsd_val]
  by_cases h0 : inC hM hR (q := q) (bc S.toDomSeq x) = 0
  · have : ∀ v', Ad (Wf S (Quad.move U v').U (bc S.toDomSeq x) x)⁻¹
        (hmulL (inC hM hR (q := q)) f (bc S.toDomSeq x)) = 0 := fun v' => by
      change Ad _ (((inC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ) • f (bc S.toDomSeq x)) = 0
      rw [h0]; simp [Ad]
    simp only [this]
    exact analyticAt_const
  · have h4 := inC_mem_enl4 h0
    have hQ := qgood_pts_of_cone hD hq hQG (SFBounds.bc_mem_detB S x) h4
    exact Ad_inv_apply_analyticAt (W := fun v' => Wf S (Quad.move U v').U (bc S.toDomSeq x) x)
      (fun Z => Ad_Wf_analyticAt (fun v' => (Quad.move U v').U) (move_val_analyticAt U v) hnn
        (SFBounds.bc_mem_detB S x) (mem_blockOf_bcB x) hQ Z) analyticAt_const

/-- **`Q'^*χ` is covariant** under the cone conditions near `□` at both configurations. -/
lemma Qsd_inC_gauge {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    Qsd S (U.gauge u) (hmulL (inC hM hR (q := q)) (fun x => Ad (u x) (f x))) =
      fun x => Ad (u x) (Qsd S U (hmulL (inC hM hR (q := q)) f) x) := by
  rw [hmulL_gauge]
  set g := hmulL (inC hM hR (q := q)) f with hgd
  funext x
  by_cases h0 : inC hM hR (q := q) (bc S.toDomSeq x) = 0
  · have hz : g (bc S.toDomSeq x) = 0 := by
      change ((inC hM hR (q := q) (bc S.toDomSeq x) : ℝ) : ℂ) • (_ : Mat) = 0
      rw [h0]; simp
    have h1 : Qsd S (U.gauge u) (fun z => Ad (u z) (g z)) x = 0 := by
      rw [Qsd_val]
      show Ad (Wf S (U.gauge u) (bc S.toDomSeq x) x)⁻¹ (Ad (u (bc S.toDomSeq x)) (g (bc S.toDomSeq x))) = 0
      rw [hz]; simp [Ad]
    have h2 : Qsd S U g x = 0 := by
      rw [Qsd_val, hz]; simp [Ad]
    rw [h1, h2]; simp [Ad]
  · have h4 := inC_mem_enl4 h0
    exact Qsd_cov_at hnn U u g x (qgood_pts_of_cone hD hq hQU (SFBounds.bc_mem_detB S x) h4)
      (qgood_pts_of_cone hD hq hQV (SFBounds.bc_mem_detB S x) h4)

/-- **`𝒜_{□,κ}` is analytic along the moves** at a quadruple with the cone conditions near `□` and the compressed kernel
of the local scalar operator invertible. -/
theorem gwA_analyticAt {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U)
    (hK : IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (Quad.move U v).U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v).U))))
    (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => gwA hme heM hD hG κ (Quad.move U v').U hq f) v := by
  have hg := Qsd_inC_analyticAt hD hq hnn U v hQG f
  have hG' : AnalyticAt ℂ (fun v' => eclm (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
      (Quad.move U v').U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))) v :=
    eclm_analyticAt (cubeGp'_analyticAt hme heM hD hq he hmM U v hQG hK)
  have hw := (clm_apply_analyticAt hG' hg).fun_const_smul (c := a2)
  have hpw := linear_analyticAt (piF0 hG Set.univ : Op) hw
  refine SFBounds.pi_analyticAt fun x => ?_
  exact Dfw_analyticAt_of_links 1 (move_val_analyticAt U v) (fun z => analyticAt_pi_iff.1 hpw z) κ x

/-- **`𝒜_{□,κ}` is covariant** under the cone conditions near `□` at both configurations. -/
lemma gwA_gauge {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    gwA hme heM hD hG κ (U.gauge u) hq (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (gwA hme heM hD hG κ U hq f x) := by
  have hQ := Qsd_inC_gauge hD hq hnn U u hQU hQV f
  have hGp := cubeGp'_gauge hme heM hD hq he hmM U u hQU hQV (Qsd S U (hmulL (inC hM hR (q := q)) f))
  set w := Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Qsd S U (hmulL (inC hM hR (q := q)) f)) with hw
  have hpi : (piF0 hG Set.univ : Op) (a2 • fun x => Ad (u x) (w x)) =
      fun x => Ad (u x) ((piF0 hG Set.univ : Op) (a2 • w) x) := by
    funext x
    have e1 : (piF0 hG Set.univ : Op) (a2 • fun x => Ad (u x) (w x)) x = a2 • piProj hG (Ad (u x) (w x)) := by
      simp [piF0, proj_smul]
    have e2 : (piF0 hG Set.univ : Op) (a2 • w) x = a2 • piProj hG (w x) := by
      have hs : (a2 • w) x = a2 • w x := rfl
      simp [piF0, hs, proj_smul]
    rw [e1, e2, proj_Ad hG (huG x), Ad_smul]
  funext x
  show Dfw 1 (U.gauge u) κ ((piF0 hG Set.univ : Op)
      (a2 • Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (U.gauge u)
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (U.gauge u))
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (Qsd S (U.gauge u) (hmulL (inC hM hR (q := q)) (fun x => Ad (u x) (f x)))))) x =
    Ad (u x) (Dfw 1 U κ ((piF0 hG Set.univ : Op) (a2 • w)) x)
  rw [hQ]
  erw [hGp]
  erw [hpi]
  exact Dfw_gauge_at (U.gauge u) U u κ x rfl _

open scoped Classical in
/-- **The family of `𝒜_{□,κ}`** with the radius `2`, data → sources. -/
theorem gwA_family (G : GaugeGroup N) (hG : G.LieInput) (κ : Fin 4) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (RW : ℕ) (hRW : 2 ≤ RW) {cw c b θ : ℝ}
    (hcw : cw ≤ c) (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (gwA hme heM hD hG κ U hq) (enl q 6) b 1 θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
      IsWalkFamily G pointDataKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) b 1 θ ω (fun _ => b)
        (fun q => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q Φ) := by
  classical
  refine one_cube_family G 2 hRW pointDataKind sourceKind cw b 1 θ hb hθ
    (pointData_nonneg) (fun _ _ => rfl) (fun _ _ => rfl)
    (hb_zero _ _ source_zero pointData_nonneg hb 1 θ) _ ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwA_loc hme heM hD hG κ hq he hnn (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨hQG, -, -, hK⟩ := hIn q hq _ α α₁ hα hα₁ hc hs
    exact gwA_analyticAt hme heM hD hG κ hq he (cubeT_mM hme heM hD hq hm2) hnn U v hQG hK f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    exact gwA_gauge hme heM hD hG κ hq he (cubeT_mM hme heM hD hq hm2) hnn Φ.U u hu
      (hIn q hq _ α α₁ hα hα₁ hc hs).1 (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1 f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

end WalkFamilies
end CoreLean

end

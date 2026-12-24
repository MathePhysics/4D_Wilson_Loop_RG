module

public import CoreLean.GT7

@[expose] public section

/-! # `lem:g-walks`: `𝒯⁵_{□,κ}` is covariant, and its family

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968), `𝒯⁵_□`, (W2) and the family. Each factor of
`D_κ(πG_q)Q'^*_□((1 − χ)C_□ + χC_□(1 − χ))Q'_□(πG_q)𝒢_□` intertwines `Ad_u` under the cone conditions near `□` at
`𝐔` and `𝐔^u`: `𝒢_□` (`gwG_gauge`), `G'_□` (`cubeGp'_gauge`) and `π` (`proj_Ad`), `Q'_□` and `Q'^*_□` of the local
sequence at every point of its determining set (`Qd_cov_near`, `Qsd_cov_at`, with the cone conditions from
`cubeT_pts_good`), `C_□` (`localInv_gauge`), `χ` (`hmulL_gauge`), and `D_κ` (`Dfw_gauge_at`). The family follows from
`one_cube_family_gen` with the radius `2`, sources (`1`-forms) to sources.
* `t5P`, `t5mid`, `gwT5op_eq`, `t5P_gauge`, `QdT_gauge`, `QsdT_gauge`, `t5mid_gauge`, `gwT5_gauge`, `gwT5_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox
  WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a2" => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)

/-- **`πG_q`.** -/
def t5P {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : Op :=
  (piF0 hG Set.univ : Op) * Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U

/-- **`(1 − χ)C_□ + χC_□(1 − χ)`.** -/
def t5mid {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : Op :=
  (1 - hmulL (inC hM hR (q := q))) * gwCl hme heM hD hG U q hq +
    hmulL (inC hM hR (q := q)) * gwCl hme heM hD hG U q hq * (1 - hmulL (inC hM hR (q := q)))

lemma gwT5op_eq {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    gwT5op hme heM hD hG U hq = t5P hme heM hD hG U hq * QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U *
      t5mid hme heM hD hG U hq * QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U * t5P hme heM hD hG U hq := rfl

/-- **`πG_q` is covariant.** -/
lemma t5P_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (he : 2 ≤ e) (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    t5P hme heM hD hG (U.gauge u) hq (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (t5P hme heM hD hG U hq f x) := by
  have hGp := cubeGp'_gauge hme heM hD hq he hmM U u hQU hQV f
  set w := Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) f with hw
  have hpi : (piF0 hG Set.univ : Op) (a2 • fun x => Ad (u x) (w x)) =
      fun x => Ad (u x) ((piF0 hG Set.univ : Op) (a2 • w) x) := by
    funext x
    have e1 : (piF0 hG Set.univ : Op) (a2 • fun x => Ad (u x) (w x)) x = a2 • piProj hG (Ad (u x) (w x)) := by
      simp [piF0, proj_smul]
    have e2 : (piF0 hG Set.univ : Op) (a2 • w) x = a2 • piProj hG (w x) := by
      have hs : (a2 • w) x = a2 • w x := rfl
      simp [piF0, hs, proj_smul]
    rw [e1, e2, proj_Ad hG (huG x), Ad_smul]
  show (piF0 hG Set.univ : Op) (a2 • Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (U.gauge u)
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (U.gauge u))
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => Ad (u x) (f x))) =
    fun x => Ad (u x) ((piF0 hG Set.univ : Op) (a2 • w) x)
  rw [hGp]
  exact hpi

/-- **`Q'_□` of the local sequence is covariant** under the cone conditions near `□`. -/
lemma QdT_gauge {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u))
    (f : Fine → Mat) :
    QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM (U.gauge u) (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U f x) := by
  have hn := hn_of_mM (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hmM
  exact Qd_cov_near hn U u f (X := Set.univ) (fun y hy => absurd (Set.mem_univ _) hy)
    (fun y hy _ => cubeT_pts_good hme heM hD hq he U hQU (SFBounds.toBP _ y hy))
    (fun y hy _ => cubeT_pts_good hme heM hD hq he (U.gauge u) hQV (SFBounds.toBP _ y hy))

/-- **`Q'^*_□` of the local sequence is covariant** under the cone conditions near `□`. -/
lemma QsdT_gauge {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u))
    (f : Fine → Mat) :
    QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM (U.gauge u) (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U f x) := by
  have hn := hn_of_mM (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hmM
  funext x
  have hy := SFBounds.bc_mem_detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) x
  exact Qsd_cov_at hn U u f x (cubeT_pts_good hme heM hD hq he U hQU (SFBounds.toBP _ _ hy))
    (cubeT_pts_good hme heM hD hq he (U.gauge u) hQV (SFBounds.toBP _ _ hy))

/-- **`(1 − χ)C_□ + χC_□(1 − χ)` is covariant** under the cone conditions near `□`. -/
lemma t5mid_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    t5mid hme heM hD hG (U.gauge u) hq (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (t5mid hme heM hD hG U hq f x) := by
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  have hL : ∀ W : Config N (SequenceAverages.N0 S), blockDirichletLocalInv hM hR hme heM hD hG W q =
      gwCl hme heM hD hG W q hq := fun W => by
    unfold blockDirichletLocalInv gwCl; exact dite_eq_left hq
  have hC : ∀ g : Fine → Mat, gwCl hme heM hD hG (U.gauge u) q hq (fun x => Ad (u x) (g x)) =
      fun x => Ad (u x) (gwCl hme heM hD hG U q hq g x) := fun g => by
    rw [← hL, ← hL]; exact localInv_gauge hme heM hD hG hq he hn2 U u huG hQU hQV g
  have h1 : ∀ g : Fine → Mat, (1 - hmulL (inC hM hR (q := q)) : Op) (fun x => Ad (u x) (g x)) =
      fun x => Ad (u x) ((1 - hmulL (inC hM hR (q := q)) : Op) g x) := fun g => by
    rw [one_sub_hmulL, one_sub_hmulL]
    exact hmulL_gauge (fun z => 1 - inC hM hR (q := q) z) u g
  show (1 - hmulL (inC hM hR (q := q)) : Op) (gwCl hme heM hD hG (U.gauge u) q hq (fun x => Ad (u x) (f x))) +
      hmulL (inC hM hR (q := q)) (gwCl hme heM hD hG (U.gauge u) q hq
        ((1 - hmulL (inC hM hR (q := q)) : Op) (fun x => Ad (u x) (f x)))) =
    fun x => Ad (u x) (((1 - hmulL (inC hM hR (q := q)) : Op) (gwCl hme heM hD hG U q hq f) +
      hmulL (inC hM hR (q := q)) (gwCl hme heM hD hG U q hq ((1 - hmulL (inC hM hR (q := q)) : Op) f))) x)
  rw [hC, h1, h1, hC, hmulL_gauge]
  funext x
  exact (Ad_add _ _ _).symm

/-- **`𝒯⁵_{□,κ}` is covariant** under the cone conditions near `□` at both configurations and the covariance of the
vector local inverse. -/
lemma gwT5_gauge {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u))
    (hGcov : ∀ A : Forms, vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) =
      AdF1 u (vectorCubeGreen hM hR hme heM hD hG U q A))
    (J : Forms) :
    gwT5 hme heM hD hG κ (U.gauge u) hq (AdF1 u J) = AdF0 u (gwT5 hme heM hD hG κ U hq J) := by
  set g := gwG hG hM hR hme heM hD U q J with hg
  set w1 := t5P hme heM hD hG U hq g with hw1
  set w2 := QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U w1 with hw2
  set w3 := t5mid hme heM hD hG U hq w2 with hw3
  set w4 := QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U w3 with hw4
  set w5 := t5P hme heM hD hG U hq w4 with hw5
  have e0 : gwG hG hM hR hme heM hD (U.gauge u) q (AdF1 u J) = fun x => Ad (u x) (g x) :=
    gwG_gauge hme heM hD hG q U u hGcov J
  have e1 := t5P_gauge hme heM hD hG hq he hmM U u huG hQU hQV g
  have e2 := QdT_gauge hme heM hD hq he hmM U u hQU hQV w1
  have e3 := t5mid_gauge hme heM hD hG hq he hnn U u huG hQU hQV w2
  have e4 := QsdT_gauge hme heM hD hq he hmM U u hQU hQV w3
  have e5 := t5P_gauge hme heM hD hG hq he hmM U u huG hQU hQV w4
  have hT : ∀ W : Config N (SequenceAverages.N0 S), ∀ K : Forms, gwT5 hme heM hD hG κ W hq K =
      DdL true W κ (t5P hme heM hD hG W hq (QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM W
        (t5mid hme heM hD hG W hq (QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM W
          (t5P hme heM hD hG W hq (gwG hG hM hR hme heM hD W q K)))))) := fun W K => rfl
  rw [hT, hT, e0, e1, e2, e3, e4, e5]
  funext x
  exact Dfw_gauge_at (U.gauge u) U u κ x rfl _

open scoped Classical in
/-- **The family of `𝒯⁵_{□,κ}`** with the radius `2`, sources (`1`-forms) → sources. -/
theorem gwT5_family (G : GaugeGroup N) (hG : G.LieInput) (κ : Fin 4) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (RW : ℕ) (hRW : 2 ≤ RW) {cw c b θ : ℝ} (hcw : cw ≤ c) (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U)
    (hInG : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → GwIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwT5 hme heM hD hG κ U hq) (enl q 6) b 0 θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) b 0 θ ω
        (fun _ => b) (fun q => oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q Φ) := by
  have hn1 : ∀ U (f : Forms) y, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U f y :=
    fun U f y => (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg U f y
  refine one_cube_family_gen G 2 hRW sourceKind1 sourceKind cw b 0 θ hb hθ hn1
    (hb_zero _ _ source_zero hn1 hb 0 θ) (fun u => funext fun x => by simp [sourceKind, Ad]) _ ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwT5_loc hme heM hD hG κ hq he (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact gwT5_analyticAt hme heM hD hG κ hq he hm2 U v (hInG q hq _ α α₁ hα hα₁ hc hs)
      (hIn q hq _ α α₁ hα hα₁ hc hs).2.2.2 f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    have hcov := (cube_cov_inputs hme heM hD hG hq (le_refl m') he hML hRM hmM Φ.U u hu
      (hInG q hq _ α α₁ hα hα₁ hc hs).1 (hInG q hq _ β β₁ hβ hβ₁ hc' hs').1).1
    exact gwT5_gauge hme heM hD hG κ hq he (cubeT_mM hme heM hD hq hm2) hnn Φ.U u hu
      (hIn q hq _ α α₁ hα hα₁ hc hs).1 (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1 hcov f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

end WalkFamilies
end CoreLean

end

module

public import CoreLean.LAOpParamTransport
public import CoreLean.StepActGridFam
public import CoreLean.StepActGridSet

@[expose] public section

/-! # The operators with parameters of a step under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`: the operators `Γ(s)` and `T(s)` of a step at a pair and at parameters
which vanish outside the union `P` of cubes of `π_{n+1}` are carried by a grid map of `P` to those of the second step at the
transported pair and parameters. The walks with `s_ω ≠ 0` have `X⁺(ω) ⊂ P` (`cf_Xplus`), Lemma `lem:walk-locality` carries
their terms (`famTransport_stΓ`, `famTransport_stT`), and their parameters agree (`cf_map`).
* `ActGrid.tr`: the transport of the functions on the bonds of the layers whose first end has its neighbourhood in `P`;
* `ActGrid.famΓ_map`, `ActGrid.famT_map`: the families of the real versions; `ActGrid.opΓ_map`, `ActGrid.opT_map`. -/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing LatticePaths Contracted Contracted.Grid
  GridMaps RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

set_option hygiene false in
local notation "TT'" => walkSeq S' n mw hmw' hC'

/-- **The family of the real version of `Γ_S`** of two steps on the sequences of a grid map (stated for the bundled
grid, whose fields are not unfolded). -/
theorem famΓ_grid (W : GridMaps.WGrid) {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {γ CD CD' : ℝ}
    {hj : W.n + 1 ≤ W.S.k} {hj' : W.n + 1 ≤ W.S'.k} (A : ActStep hG rM F hj W.hmw W.hC γ CD)
    (A' : ActStep hG rM F hj' W.hmw' W.hC' γ CD') {Sb : Set (Fin 4 × Site (nn (hS W.S) W.S.mT W.S.k W.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS W.S') W.S'.mT W.S'.k W.n))} (hSb : Sb ⊆ bStarO W.S W.n) (hSb' : Sb' ⊆ bStarO W.S' W.n)
    (hcorr : W.SbCorr Sb Sb') (hO : W.InRegion) (hB : W.Built) (hΩ : W.S.Ω (W.n + 2) = ∅) (hΩ' : W.S'.Ω (W.n + 2) = ∅)
    (hRX : 32 * W.S.L ≤ F.RX) (hRWX : F.RW ≠ F.RX) (hγ : 0 < γ) (hT : 10 * W.S.L ^ W.S.mM < W.S.L ^ W.S.mT)
    (hm : W.m' = F.m') (he : W.e = F.e)
    (hT' : 10 * W.S'.L ^ W.S'.mM < W.S'.L ^ W.S'.mT) :
    FamTransport W.τ W.hk W.transportD W.transportD (F.dom G γ (T := W.T) W.n (hM := A.hM) (hR := A.hR)) (fun ω => ω.X)
      (fun ω => ω.X) (A.ωΓ Sb) (A.KΓ Sb) (A'.ωΓ Sb') (A'.KΓ Sb') := by
  have h5 : 5 ≤ W.S.L := by have := A.h28; show 5 ≤ W.S.L; omega
  have hδ : 0 ≤ F.δU := by linarith only [F.δI_pos, F.δI_le]
  have h1 := A.size
  have h2 := A'.size
  -- the terms are long, and the proofs in them are substituted, so that they are not unfolded in a comparison
  have key : ∀ (m' e : ℕ) (_ : W.m' = m') (_ : W.e = e) (hme : m' + 1 ≤ e)
      (hM : 12 ≤ W.T.L ^ W.T.mM) (hR : 12 * W.T.L ≤ W.T.R) (hD : GridDirichlet W.T hM hR (Set.univ : Set (Tor (ellT W.T.L W.T.mT))))
      (heM : e + 1 ≤ W.T.mM) (hM' : 12 ≤ W.T'.L ^ W.T'.mM) (hR' : 12 * W.T'.L ≤ W.T'.R)
      (hD' : GridDirichlet W.T' hM' hR' (Set.univ : Set (Tor (ellT W.T'.L W.T'.mT)))) (heM' : e + 1 ≤ W.T'.mM)
      (_ : UnitPieces (hmw := W.hmw) (hC := W.hC) (hM := hM) (hR := hR) hG hD hme heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE
        F.cGam F.cGam' F.cGam'U γ F.β F.aw rM F.γr F.γbF F.γbU F.CU F.δU CD F.δI F.CinvU F.γf Sb)
      (_ : UnitPieces (hmw := W.hmw') (hC := W.hC') (hM := hM') (hR := hR') hG hD' hme heM' F.RW F.RX F.hRW F.hRXW F.ccube F.cE
        F.cGam F.cGam' F.cGam'U γ F.β F.aw rM F.γr F.γbF F.γbU F.CU F.δU CD' F.δI F.CinvU F.γf Sb'),
      FamTransport W.τ W.hk W.transportD W.transportD (F.dom G γ (T := W.T) W.n (hM := hM) (hR := hR)) (fun ω => ω.X)
        (fun ω => ω.X) (Sum.elim (stωF hD F.RW F.RX F.hRW F.hRXW) (stFU hG hD hme heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).ω)
        (realD (Sum.elim (stKF hG hD hme heM F.RW F.RX F.hRW F.hRXW F.γbF Sb) (stFU hG hD hme heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).K) hG)
        (Sum.elim (stωF hD' F.RW F.RX F.hRW F.hRXW) (stFU hG hD' hme heM' F.RW F.RX F.hRW F.hRXW F.γbU Sb').ω)
        (realD (Sum.elim (stKF hG hD' hme heM' F.RW F.RX F.hRW F.hRXW F.γbF Sb') (stFU hG hD' hme heM' F.RW F.RX F.hRW F.hRXW F.γbU Sb').K) hG) := by
    rintro _ _ rfl rfl hme hM hR hD heM hM' hR' hD' heM' h3 h4
    obtain rfl : W.hM = hM := rfl
    obtain rfl : W.hR = hR := rfl
    obtain rfl : W.hD = hD := rfl
    obtain rfl : W.heM = heM := rfl
    obtain rfl : W.hme = hme := rfl
    obtain rfl : W.hM' = hM' := rfl
    obtain rfl : W.hR' = hR' := rfl
    obtain rfl : W.hD' = hD' := rfl
    obtain rfl : W.heM' = heM' := rfl
    exact W.famTransport_realD hG (W.famTransport_stΓ hG F.hRW F.hRXW h3 h4 hcorr hO hB hΩ hΩ' h5 hRX hRWX hγ hδ h1 hT h2
      hT')
  exact key F.m' F.e hm he F.hme A.hM A.hR A.hD A.heM A'.hM A'.hR A'.hD A'.heM (A.fam Sb hSb).1 (A'.fam Sb' hSb').1

/-- **The family of the real version of `Γ_S^{-1/2}`** of two steps on the sequences of a grid map (stated for the bundled
grid, whose fields are not unfolded). -/
theorem famT_grid (W : GridMaps.WGrid) {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {γ CD CD' : ℝ}
    {hj : W.n + 1 ≤ W.S.k} {hj' : W.n + 1 ≤ W.S'.k} (A : ActStep hG rM F hj W.hmw W.hC γ CD)
    (A' : ActStep hG rM F hj' W.hmw' W.hC' γ CD') {Sb : Set (Fin 4 × Site (nn (hS W.S) W.S.mT W.S.k W.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS W.S') W.S'.mT W.S'.k W.n))} (hSb : Sb ⊆ bStarO W.S W.n) (hSb' : Sb' ⊆ bStarO W.S' W.n)
    (hcorr : W.SbCorr Sb Sb') (hO : W.InRegion) (hB : W.Built) (hΩ : W.S.Ω (W.n + 2) = ∅) (hΩ' : W.S'.Ω (W.n + 2) = ∅)
    (hRX : 32 * W.S.L ≤ F.RX) (hRWX : F.RW ≠ F.RX) (hγ : 0 < γ) (hγr : 0 < F.γr) (hT : 10 * W.S.L ^ W.S.mM < W.S.L ^ W.S.mT)
    (hm : W.m' = F.m') (he : W.e = F.e)
    (hT' : 10 * W.S'.L ^ W.S'.mM < W.S'.L ^ W.S'.mT) :
    FamTransport W.τ W.hk W.transportD W.transportD (F.dom G γ (T := W.T) W.n (hM := A.hM) (hR := A.hR)) (fun ω => ω.X)
      (fun ω => ω.X) (A.ωT Sb) (A.KT Sb) (A'.ωT Sb') (A'.KT Sb') := by
  have h5 : 5 ≤ W.S.L := by have := A.h28; show 5 ≤ W.S.L; omega
  have hδ : 0 ≤ F.δU := by linarith only [F.δI_pos, F.δI_le]
  have h1 := A.size
  have h2 := A'.size
  -- the terms are long, and the proofs in them are substituted, so that they are not unfolded in a comparison
  have key : ∀ (m' e : ℕ) (_ : W.m' = m') (_ : W.e = e) (hme : m' + 1 ≤ e)
      (hM : 12 ≤ W.T.L ^ W.T.mM) (hR : 12 * W.T.L ≤ W.T.R) (hD : GridDirichlet W.T hM hR (Set.univ : Set (Tor (ellT W.T.L W.T.mT))))
      (heM : e + 1 ≤ W.T.mM) (hM' : 12 ≤ W.T'.L ^ W.T'.mM) (hR' : 12 * W.T'.L ≤ W.T'.R)
      (hD' : GridDirichlet W.T' hM' hR' (Set.univ : Set (Tor (ellT W.T'.L W.T'.mT)))) (heM' : e + 1 ≤ W.T'.mM)
      (_ : UnitPieces (hmw := W.hmw) (hC := W.hC) (hM := hM) (hR := hR) hG hD hme heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE
        F.cGam F.cGam' F.cGam'U γ F.β F.aw rM F.γr F.γbF F.γbU F.CU F.δU CD F.δI F.CinvU F.γf Sb)
      (_ : UnitPieces (hmw := W.hmw') (hC := W.hC') (hM := hM') (hR := hR') hG hD' hme heM' F.RW F.RX F.hRW F.hRXW F.ccube F.cE
        F.cGam F.cGam' F.cGam'U γ F.β F.aw rM F.γr F.γbF F.γbU F.CU F.δU CD' F.δI F.CinvU F.γf Sb'),
      FamTransport W.τ W.hk W.transportD W.transportD (F.dom G γ (T := W.T) W.n (hM := hM) (hR := hR)) (fun ω => ω.X)
        (fun ω => ω.X) (stωT hG hD hme heM F.RW F.RX F.hRW F.hRXW F.γbU Sb)
        (realD (stKT hG hD hme heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU F.γr Sb) hG)
        (stωT hG hD' hme heM' F.RW F.RX F.hRW F.hRXW F.γbU Sb')
        (realD (stKT hG hD' hme heM' F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU F.γr Sb') hG) := by
    rintro _ _ rfl rfl hme hM hR hD heM hM' hR' hD' heM' h3 h4
    obtain rfl : W.hM = hM := rfl
    obtain rfl : W.hR = hR := rfl
    obtain rfl : W.hD = hD := rfl
    obtain rfl : W.heM = heM := rfl
    obtain rfl : W.hme = hme := rfl
    obtain rfl : W.hM' = hM' := rfl
    obtain rfl : W.hR' = hR' := rfl
    obtain rfl : W.hD' = hD' := rfl
    obtain rfl : W.heM' = heM' := rfl
    exact W.famTransport_realD hG (W.famTransport_stT hG F.hRW F.hRXW h3 h4 hcorr hO hB hΩ hΩ' h5 hRX hRWX hγ hδ h1 hT h2
      hT' hγr)
  exact key F.m' F.e hm he F.hme A.hM A.hR A.hD A.heM A'.hM A'.hR A'.hD A'.heM (A.fam Sb hSb).1 (A'.fam Sb' hSb').1

namespace ActGrid

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S S' : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {hj' : n + 1 ≤ S'.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hmw' : mw ≤ (oldSeq S' n).mM} {hC' : RetainedBaseCells (oldSeq S' n) mw} {γ CD CD' : ℝ}
  {A : ActStep hG rM F hj hmw hC γ CD} {A' : ActStep hG rM F hj' hmw' hC' γ CD'}
  {P : Finset (scaleGrid S (n + 1)).Idx} (D : ActGrid A A' P)

/-- **The transport of the functions on the bonds of the layers** with the first end in the interior of `P`. -/
def tr : (LBond (TT) → Mat) →L[ℂ] (LBond (TT') → Mat) := D.W.inn.transportDc

variable {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} {Sb' : Set (Fin 4 × Site (nn (hS S') S'.mT S'.k n))}
  (hSb : Sb ⊆ bStarO S n) (hSb' : Sb' ⊆ bStarO S' n) (hcorr : D.W.inn.SbCorr Sb Sb')

lemma inn_inRegion : D.W.inn.InRegion := fun x hx => D.inRegion x (D.W.inner_sub hx)

include hSb hSb' hcorr in
/-- **The family of the real version of `Γ_S` is carried.** -/
theorem famΓ_map : FamTransport D.W.inn.τ D.W.inn.hk D.W.inn.transportD D.W.inn.transportD
    (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (fun ω => ω.X) (fun ω => ω.X) (A.ωΓ Sb) (A.KΓ Sb) (A'.ωΓ Sb')
      (A'.KΓ Sb') :=
  famΓ_grid D.W.inn A A' hSb hSb' hcorr D.inn_inRegion D.built D.hΩ D.hΩ' D.RX_ge D.RWX D.γ_pos D.wide rfl rfl D.wide'

include hSb hSb' hcorr in
/-- **The family of the real version of `Γ_S^{-1/2}` is carried.** -/
theorem famT_map : FamTransport D.W.inn.τ D.W.inn.hk D.W.inn.transportD D.W.inn.transportD
    (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (fun ω => ω.X) (fun ω => ω.X) (A.ωT Sb) (A.KT Sb) (A'.ωT Sb')
      (A'.KT Sb') :=
  famT_grid D.W.inn A A' hSb hSb' hcorr D.inn_inRegion D.built D.hΩ D.hΩ' D.RX_ge D.RWX D.γ_pos D.γr_pos D.wide rfl rfl D.wide'

/-- **Corresponding data of the operators with parameters**: the centres `Z_0`, the parameters, which vanish outside `P` and
its image, and the quadruples. -/
structure Corr (Z : Finset (scaleGrid S n).Idx) (Z' : Finset (scaleGrid S' n).Idx) (s : (scaleGrid S (n + 1)).Idx → ℂ)
    (s' : (scaleGrid S' (n + 1)).Idx → ℂ) (Φ : Quad (TT) N) (Φ' : Quad (TT') N) : Prop where
  ne : P.Nonempty
  hZ : coarseSet S hj Z ⊆ P
  hZ' : coarseSet S' hj' Z' = (coarseSet S hj Z).image (D.φ (n + 1))
  s0 : ∀ C, C ∉ P → s C = 0
  s0' : ∀ C', C' ∉ P.image (D.φ (n + 1)) → s' C' = 0
  ss : ∀ C ∈ P, s' (D.φ (n + 1) C) = s C
  adm : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm P) Φ
  adm' : Admissible A'.hD F.RW (F.dom G γ (T := TT') n (hM := A'.hM) (hR := A'.hR)) (A'.Zm (P.image (D.φ (n + 1)))) Φ'
  eqOn : Φ'.EqOn (D.W.τ.transportQuad (gfine S (n + 1) P) Φ) (D.W.τ.map '' gfine S (n + 1) P)
  good : D.W.τ.σ = 1 ∨ ∀ x ∈ D.W.inn.X, SGoodCOn (S := TT) D.W.inn.X Φ.U x ((TT).toDomSeq.sc x + 1)

variable {Z : Finset (scaleGrid S n).Idx} {Z' : Finset (scaleGrid S' n).Idx} {s : (scaleGrid S (n + 1)).Idx → ℂ}
  {s' : (scaleGrid S' (n + 1)).Idx → ℂ} {Φ : Quad (TT) N} {Φ' : Quad (TT') N}

namespace Corr

variable {D} (H : D.Corr Z Z' s s' Φ Φ')

include H in
lemma hZP' : coarseSet S' hj' Z' ⊆ P.image (D.φ (n + 1)) := by rw [H.hZ']; exact Finset.image_subset_image H.hZ

include H in
/-- The walks with `s_ω ≠ 0` lie in the interior of `P`. -/
lemma sub {ω : RWalk A.hD F.RW} (hω : A.cf Z s ω ≠ 0) : ω.X ⊆ D.W.inn.X :=
  D.W.X_sub_inner fun _ hx => A.cf_Xplus Z H.hZ H.s0 ω hω (xplusF_sub_Xplus n ω hx)

include H in
/-- The walks of the second step with `s'_ω ≠ 0` lie in the image of the interior of `P`. -/
lemma sub' {ω' : RWalk A'.hD F.RW} (hω : A'.cf Z' s' ω' ≠ 0) : ω'.X ⊆ D.W.inn.τ.map '' D.W.inn.X := by
  have h1 : xplusF (S'.L ^ n) ω'.X ⊆ D.τ.map '' gfine S (n + 1) P := by
    exact fun x hx => (Set.ext_iff.1 D.image_gfine x).2 (A'.cf_Xplus Z' H.hZP' H.s0' ω' hω (xplusF_sub_Xplus n ω' hx))
  rw [D.hL] at h1
  have h2 := (xplus_sub_iff _ _ _).1 h1
  have h3 := D.W.image_inner
  exact h2.trans h3.ge

include H in
/-- The parameters of corresponding walks agree. -/
lemma cf_eq {ω : RWalk A.hD F.RW} {ω' : RWalk A'.hD F.RW} (hX : ω.X ⊆ D.W.inn.X)
    (h : WalkImage D.W.inn.τ D.W.inn.hk ω ω') : A'.cf Z' s' ω' = A.cf Z s ω :=
  D.cf_map H.ne H.hZ H.hZ' H.s0 H.s0' H.ss h (hX.trans D.W.inner_sub)

include H in
/-- The quadruples correspond on the walks in the interior of `P`. -/
lemma eq_walk {Y : Set (Site (SequenceAverages.N0 (TT)))} (hY : Y ⊆ D.W.inn.X) :
    D.W.inn.τ.QuadCorr Y Φ Φ' := by
  refine ⟨?_, H.good.imp_right fun h x hx => h x (hY hx)⟩
  have hYX : Y ⊆ gfine S (n + 1) P := hY.trans D.W.inner_sub
  show Φ'.EqOn ((D.W.τ.restrict D.W.inner_sub).transportQuad Y Φ) (D.W.τ.map '' Y)
  rw [D.W.τ.transportQuad_restrict D.W.inner_sub hY]
  exact Quad.EqOn.trans' (H.eqOn.mono (image_mono hYX)) (D.W.τ.transportQuad_eqOn hYX hYX Φ)

include D in
lemma hκM' {κ : ℝ} (hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM) : 2 ^ 17 * κ ≤ F.δI * (S'.L : ℝ) ^ S'.mM := by
  rw [D.hL, D.hmM]; exact hκM

variable {κ : ℝ} (hκ : 0 ≤ κ) (hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM)
  (hs : ∀ C, C ∉ coarseSet S hj Z → ‖s C‖ ≤ Real.exp κ) (hs' : ∀ C, C ∉ coarseSet S' hj' Z' → ‖s' C‖ ≤ Real.exp κ) (f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ)

include H hSb hSb' hcorr hκ hκM hs hs' in
/-- **`Γ'(s') ∘ τ = τ ∘ Γ(s)`.** -/
theorem opΓ_map : A'.opΓ Sb' Z' s' Φ' (D.tr f) = D.tr (A.opΓ Sb Z s Φ f) := by
  have hsum := A.summableΓ H.hZ H.s0 hκ hκM hs H.adm hSb
  have hsum' := A'.summableΓ H.hZP' H.s0' hκ (hκM' (D := D) hκM) hs' H.adm' hSb'
  have h1 : A.opΓ Sb Z s Φ f = ∑' ι, A.cf Z s (A.ωΓ Sb ι) • A.KΓ Sb ι Φ f :=
    (ContinuousLinearMap.apply ℂ (LBond (TT) → Mat) f).map_tsum hsum
  have h2 : A'.opΓ Sb' Z' s' Φ' (D.tr f) = ∑' ι, A'.cf Z' s' (A'.ωΓ Sb' ι) • A'.KΓ Sb' ι Φ' (D.tr f) :=
    (ContinuousLinearMap.apply ℂ (LBond (TT') → Mat) (D.tr f)).map_tsum hsum'
  rw [h1, h2]
  exact coefSum_transport D.W.inn.τ D.W.inn.hk D.W.inn.transportD D.tr (D.famΓ_map hSb hSb' hcorr)
    (fun ι => A.cf Z s (A.ωΓ Sb ι)) (fun ι' => A'.cf Z' s' (A'.ωΓ Sb' ι')) (fun ι h => H.sub h) (fun ι' h => H.sub' h)
    (fun ι ι' hX h => H.cf_eq hX h) Φ Φ' (fun ι h => A.adm H.hZ H.s0 H.adm _ h) (fun ι h => H.eq_walk (H.sub h)) f
    (hsum.map (ContinuousLinearMap.apply ℂ (LBond (TT) → Mat) f) (ContinuousLinearMap.apply ℂ _ f).continuous)

include H hSb hSb' hcorr hκ hκM hs hs' in
/-- **`T'(s') ∘ τ = τ ∘ T(s)`.** -/
theorem opT_map : A'.opT Sb' Z' s' Φ' (D.tr f) = D.tr (A.opT Sb Z s Φ f) := by
  have hsum := A.summableT H.hZ H.s0 hκ hκM hs H.adm hSb
  have hsum' := A'.summableT H.hZP' H.s0' hκ (hκM' (D := D) hκM) hs' H.adm' hSb'
  have h1 : A.opT Sb Z s Φ f = ∑' ι, A.cf Z s (A.ωT Sb ι) • A.KT Sb ι Φ f :=
    (ContinuousLinearMap.apply ℂ (LBond (TT) → Mat) f).map_tsum hsum
  have h2 : A'.opT Sb' Z' s' Φ' (D.tr f) = ∑' ι, A'.cf Z' s' (A'.ωT Sb' ι) • A'.KT Sb' ι Φ' (D.tr f) :=
    (ContinuousLinearMap.apply ℂ (LBond (TT') → Mat) (D.tr f)).map_tsum hsum'
  rw [h1, h2]
  exact coefSum_transport D.W.inn.τ D.W.inn.hk D.W.inn.transportD D.tr (D.famT_map hSb hSb' hcorr)
    (fun ι => A.cf Z s (A.ωT Sb ι)) (fun ι' => A'.cf Z' s' (A'.ωT Sb' ι')) (fun ι h => H.sub h) (fun ι' h => H.sub' h)
    (fun ι ι' hX h => H.cf_eq hX h) Φ Φ' (fun ι h => A.adm H.hZ H.s0 H.adm _ h) (fun ι h => H.eq_walk (H.sub h)) f
    (hsum.map (ContinuousLinearMap.apply ℂ (LBond (TT) → Mat) f) (ContinuousLinearMap.apply ℂ _ f).continuous)

end Corr

end ActGrid

end WalkFamilies
end CoreLean

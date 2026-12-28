/-
The new regular terms of a step in a region (BALABAN_CORE.tex, `thm:small-field-step`(ii)): for two steps with the same numbers
and a grid map `τ` of a polymer `W ⊆ Λ` with `τ(W) ⊆ Λ'` which carries the terms of the old action,
`𝖤'(τ(W); τ_*q) + 𝖤'^d(τ(W); τ_*q) + 𝖹'(τ(W); τ_*q) = Σ_{z ∈ T^{(n+1)} ∩ W} 𝐄^{(n+1)}(W, q, z)` (`eq:step-family-region`), and
`𝐄'^{(n+1)}(τ(W), τ_*q, τ(z)) = 𝐄^{(n+1)}(W, q, z)` for the families of the two steps.

* `ActGrid.TL_iff`, `ActGrid.ncard_TL`: the points of `T^{(n+1)}` in `W` and in `τ(W)` correspond;
* `ActGrid.famL_map`: the family of `log(Γ_S/γ_r)` is carried; `StepMap.ptGrid`: the grid map as one of `lem:pair-terms`;
* `StepMap.det_map`: `lem:pair-terms`(iii) at the step; `new_terms_region`: the theorem.
-/
module

public import CoreLean.PairTerms15
public import CoreLean.StepNewTerms
public import CoreLean.StepActGridPair

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

set_option hygiene false in
local notation "TT'" => walkSeq S' n mw hmw' hC'

/-- The centre of a cube of `π_j` is a point of `T^{(j)}`. -/
lemma refSite_mem_TL (S : SeqDom) (j : ℕ) (c : (scaleGrid S j).Idx) :
    S.ef (refSite (N := SequenceAverages.N0 S) S.L S.mM j c) ∈ S.TL j :=
  S.ef_mem_TL_of fun μ => ⟨((c μ).val * S.L ^ S.mM : ℕ), by
    show (((c μ).val * S.L ^ (S.mM + j) : ℕ) : ZMod (SequenceAverages.N0 S)) = _
    rw [show (c μ).val * S.L ^ (S.mM + j) = S.L ^ j * ((c μ).val * S.L ^ S.mM) by rw [pow_add]; ring]
    push_cast
    ring⟩

/-- **The family of `log(Γ_S/γ_r)`** of two steps on the sequences of a grid map (stated for the bundled grid, whose fields are
not unfolded). -/
theorem famL_grid (W : GridMaps.WGrid) {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {γ CD CD' : ℝ}
    {hj : W.n + 1 ≤ W.S.k} {hj' : W.n + 1 ≤ W.S'.k} (A : ActStep hG rM F hj W.hmw W.hC W.ΩD γ CD)
    (A' : ActStep hG rM F hj' W.hmw' W.hC' W.ΩD' γ CD') {Sb : Set (Fin 4 × Site (nn (hS W.S) W.S.mT W.S.k W.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS W.S') W.S'.mT W.S'.k W.n))} (hSb : Sb ⊆ bStarO W.S W.n) (hSb' : Sb' ⊆ bStarO W.S' W.n)
    (hcorr : W.SbCorr Sb Sb') (hO : W.InRegion) (hB : W.Built) (hΩ : W.S.Ω (W.n + 2) = ∅) (hΩ' : W.S'.Ω (W.n + 2) = ∅)
    (hRX : 32 * W.S.L ≤ F.RX) (hRWX : F.RW ≠ F.RX) (hγ : 0 < γ) (hγr : 0 < F.γr) (hT : 10 * W.S.L ^ W.S.mM < W.S.L ^ W.S.mT)
    (hm : W.m' = F.m') (he : W.e = F.e)
    (hT' : 10 * W.S'.L ^ W.S'.mM < W.S'.L ^ W.S'.mT) :
    FamTransport W.τ W.hk W.transportD W.transportD (F.dom G γ (T := W.T) W.n (hM := A.hM) (hR := A.hR)) (fun ω => ω.X)
      (fun ω => ω.X)
      (A.ωL Sb) (A.KL Sb) (A'.ωL Sb') (A'.KL Sb') := by
  have h5 : 5 ≤ W.S.L := by have := A.h28; show 5 ≤ W.S.L; omega
  have hδ : 0 ≤ F.δU := by linarith only [F.δI_pos, F.δI_le]
  have h1 := A.size
  have h2 := A'.size
  -- the terms are long, and the proofs in them are substituted, so that they are not unfolded in a comparison
  have key : ∀ (m' e : ℕ) (_ : W.m' = m') (_ : W.e = e) (hme : m' + 1 ≤ e)
      (hM : 12 ≤ W.T.L ^ W.T.mM) (hR : 12 * W.T.L ≤ W.T.R) (hD : GridDirichlet W.T hM hR W.ΩD)
      (heM : e + 1 ≤ W.T.mM) (hM' : 12 ≤ W.T'.L ^ W.T'.mM) (hR' : 12 * W.T'.L ≤ W.T'.R)
      (hD' : GridDirichlet W.T' hM' hR' W.ΩD') (heM' : e + 1 ≤ W.T'.mM)
      (_ : UnitPieces (hmw := W.hmw) (hC := W.hC) (hM := hM) (hR := hR) hG hD hme heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE
        F.cGam F.cGam' F.cGam'U γ F.β F.aw rM F.γr F.γbF F.γbU F.CU F.δU CD F.δI F.CinvU F.γf Sb)
      (_ : UnitPieces (hmw := W.hmw') (hC := W.hC') (hM := hM') (hR := hR') hG hD' hme heM' F.RW F.RX F.hRW F.hRXW F.ccube F.cE
        F.cGam F.cGam' F.cGam'U γ F.β F.aw rM F.γr F.γbF F.γbU F.CU F.δU CD' F.δI F.CinvU F.γf Sb'),
      FamTransport W.τ W.hk W.transportD W.transportD (F.dom G γ (T := W.T) W.n (hM := hM) (hR := hR)) (fun ω => ω.X)
        (fun ω => ω.X)
        (stωL hG hD hme heM F.RW F.RX F.hRW F.hRXW F.γbU Sb)
        (stKL hG hD hme heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU F.γr Sb)
        (stωL hG hD' hme heM' F.RW F.RX F.hRW F.hRXW F.γbU Sb')
        (stKL hG hD' hme heM' F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU F.γr Sb') := by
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
    exact W.famTransport_stL hG F.hRW F.hRXW h3 h4 hcorr hO hB hΩ hΩ' h5 hRX hRWX hγ hδ h1 hT h2 hT' hγr
  exact key F.m' F.e hm he F.hme A.hM A.hR A.hD A.heM A'.hM A'.hR A'.hD A'.heM (A.fam Sb hSb).1 (A'.fam Sb' hSb').1

/-- **`lem:walk-locality` for the family of `log(Γ_S/γ_r)`** (stated for the bundled grid, whose fields are not unfolded). -/
theorem locL_grid (W : GridMaps.WGrid) {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {γ CD CD' : ℝ}
    {hj : W.n + 1 ≤ W.S.k} {hj' : W.n + 1 ≤ W.S'.k} (A : ActStep hG rM F hj W.hmw W.hC W.ΩD γ CD)
    (A' : ActStep hG rM F hj' W.hmw' W.hC' W.ΩD' γ CD') {Sb : Set (Fin 4 × Site (nn (hS W.S) W.S.mT W.S.k W.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS W.S') W.S'.mT W.S'.k W.n))} (hT : 10 * W.S.L ^ W.S.mM < W.S.L ^ W.S.mT)
    (hT' : 10 * W.S'.L ^ W.S'.mM < W.S'.L ^ W.S'.mT)
    (hF : FamTransport W.inn.τ W.inn.hk W.inn.transportD W.inn.transportD (F.dom G γ (T := W.T) W.n (hM := A.hM) (hR := A.hR))
      (fun ω => ω.X) (fun ω => ω.X) (A.ωL Sb) (A.KL Sb) (A'.ωL Sb') (A'.KL Sb')) :
    W.WalkLocalityConcl W.inn.transportD W.inn.transportD (F.dom G γ (T := W.T) W.n (hM := A.hM) (hR := A.hR))
      (F.dom G γ (T := W.T') W.n (hM := A'.hM) (hR := A'.hR)) (A.ωL Sb) (A.KL Sb) (A'.ωL Sb') (A'.KL Sb') :=
  W.walkLocality_of (W.hsm_of A.size hT) (W.hsm_of' A'.size hT')
    (QGamXT_corr (hM := W.hM) (hR := W.hR) (hM' := W.hM') (hR' := W.hR') W.hL W.hk G F.ccube F.cE F.RX F.cGam F.RW W.n F.cGam' γ F.β)
    (QGamXT_corr (hM := W.hM') (hR := W.hR') (hM' := W.hM) (hR' := W.hR) W.hL.symm W.hk.symm G F.ccube F.cE F.RX F.cGam F.RW W.n
      F.cGam' γ F.β) hF

namespace ActGrid

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S S' : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {hj' : n + 1 ≤ S'.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hmw' : mw ≤ (oldSeq S' n).mM} {hC' : RetainedBaseCells (oldSeq S' n) mw} {γ CD CD' : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {ΩD' : Set (Tor (ellT S'.L S'.mT))} [Fact (S'.IsWide ΩD')] {A' : ActStep hG rM F hj' hmw' hC' ΩD' γ CD'}
  {P : Finset (scaleGrid S (n + 1)).Idx} (D : ActGrid A A' P)

include D in
/-- **A point of `W` lies on `T^{(n+1)}` iff its image does.** -/
lemma TL_iff {x : Site (SequenceAverages.N0 S)} (hx : x ∈ gfine S (n + 1) P) :
    S'.ef (D.τ.map x) ∈ S'.TL (n + 1) ↔ S.ef x ∈ S.TL (n + 1) := by
  have h1 : S.L ^ (n + 1) ∣ S.L ^ (S.mM + n + 1) := pow_dvd_pow _ (by omega)
  have h2 : S.L ^ (n + 1) ∣ SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]; exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  have h3 : S.L ^ (n + 1) ∣ SequenceAverages.N0 S' := by
    rw [SequenceAverages.N0_eq, D.hL]; exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
  refine (inLat_iff S'.Lpos (SequenceAverages.N0_eq S') _).symm.trans (Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    (inLat_iff S.Lpos (SequenceAverages.N0_eq S) x))
  · exact D.τ.inLat_of_map rfl h1 h2 h3 D.hL hx h
  · exact D.τ.inLat_map rfl h1 h2 h3 D.hL hx h

omit [NeZero N] in
/-- The points of `T^{(j)}` in a set are the images of fine sites. -/
lemma TL_eq_image (S : SeqDom) (j : ℕ) (Z : Set (Tor (ellT S.L S.mT))) :
    S.TL j ∩ Z = S.ef '' {x | S.ef x ∈ S.TL j ∩ Z} := by
  refine Set.Subset.antisymm (fun z hz => ?_) (image_subset_iff.2 fun x hx => hx)
  have h0 : S.TL j ⊆ S.TL 0 := antitone_nat_of_succ_le (f := S.TL) (fun i => T_subset i) (Nat.zero_le j)
  have h : z ∈ range S.ef := by
    have h2 := range_emb (N := SequenceAverages.N0 S) S.Lpos (SequenceAverages.N0_eq S)
    exact h2.ge (h0 hz.1)
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, hz, rfl⟩

/-- **The numbers of the points of `T^{(n+1)}` in `W` and in `τ(W)` agree.** -/
lemma ncard_TL : (S'.TL (n + 1) ∩ gset S' (n + 1) (P.image (D.φ (n + 1)))).ncard = (S.TL (n + 1) ∩ gset S (n + 1) P).ncard := by
  rw [TL_eq_image S, TL_eq_image S', ncard_image_of_injective _ (emb_injective S.Lpos (SequenceAverages.N0_eq S)),
    ncard_image_of_injective _ (emb_injective S'.Lpos (SequenceAverages.N0_eq S'))]
  have e : {y | S'.ef y ∈ S'.TL (n + 1) ∩ gset S' (n + 1) (P.image (D.φ (n + 1)))} =
      D.τ.map '' {x | S.ef x ∈ S.TL (n + 1) ∩ gset S (n + 1) P} := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx, rfl⟩ := D.image_gfine.ge h2
      exact ⟨x, ⟨(D.TL_iff hx).1 h1, hx⟩, rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨(D.TL_iff h2).2 h1, D.image_gfine.subset ⟨x, h2, rfl⟩⟩
  rw [e]
  exact Set.InjOn.ncard_image fun x hx y hy h => D.τ.injOn hx.2 hy.2 h

variable {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} {Sb' : Set (Fin 4 × Site (nn (hS S') S'.mT S'.k n))}
  (hSb : Sb ⊆ bStarO S n) (hSb' : Sb' ⊆ bStarO S' n) (hcorr : D.W.inn.SbCorr Sb Sb')

include hSb hSb' hcorr in
/-- **The family of `log(Γ_S/γ_r)` is carried.** -/
theorem famL_map : FamTransport D.W.inn.τ D.W.inn.hk D.W.inn.transportD D.W.inn.transportD
    (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (fun ω => ω.X) (fun ω => ω.X)
    (A.ωL Sb) (A.KL Sb) (A'.ωL Sb') (A'.KL Sb') :=
  famL_grid D.W.inn A A' hSb hSb' hcorr D.inn_inRegion D.built D.hΩ D.hΩ' D.RX_ge D.RWX D.γ_pos D.γr_pos D.wide rfl rfl D.wide'

end ActGrid

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'}
  {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}

namespace StepMap

variable {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (m : StepMap X X' 𝒱 W)

/-- The walk settings with the grid map on `W`. -/
abbrev E : ActGrid X.A X'.A W := m.D.restr (Finset.Subset.refl W)

/-- **The second setting and the grid map of `lem:pair-terms`(iii).** -/
def ptGrid (Br : ℝ) (hBr : 1 ≤ Br) : PairTerms.PTGrid (X.pset Br hBr) (X.gs W) where
  S' := 𝒢'.S
  hL' := (by norm_num : 28 ≤ 49).trans X'.L49
  hn' := 𝒢'.step.lt_k
  hΩ' := 𝒢'.step.empty (n + 2) (by omega)
  hmw' := X'.hmw
  hMw' := X'.A.size
  hC' := X'.hC
  hM' := X'.A.hM
  hR' := X'.A.hR
  hk := m.E.hk
  hLL := m.E.hL
  hMM := m.E.hmM
  hR4 := m.E.R4
  hR4' := m.E.R4'
  hRW := X.walks.1
  hmw4 := X.walks.2.1
  hT := 𝒢.wide
  hT' := 𝒢'.wide
  τ := m.E.τw
  hv := fun h μ => by
    have h1 := m.E.τ.v_dvd h μ
    rwa [show 𝒢.S.mM + n + 1 = 𝒢.S.mM + 1 + n by omega] at h1
  hO := m.E.sub
  hO' := m.E.sub'
  ΩD' := 𝒢'.ΩD
  hWd' := 𝒢'.isWide
  hD' := X'.A.hD

/-- The bonds of the family of the determinant are the bonds of `S`. -/
lemma mem_det_Sset (Y : FluctStep 𝔫 𝒢 𝒞) (Br : ℝ) (hBr : 1 ≤ Br) (b : LBond (walkSeq 𝒢.S n 𝔫.mw Y.hmw Y.hC)) :
    b ∈ (Y.det Br hBr).Sset ↔ b ∈ sBondSet 𝒢.S n 𝒢.bs := by
  have h : ∀ {α : Type} [Fintype α] (p : α → Prop) (I : DecidablePred p) (a : α), a ∈ @Finset.filter α p I Finset.univ ↔ p a :=
    fun p I a => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ a)
  exact h _ _ b

/-- **The averages of the configuration of the pair `q` are good on `X_-`**, the region of the pair terms, where they read the pair in
the region of the grid map only, or the directions are not permuted: the hypothesis of `lem:pair-terms`(iii) at the step. -/
def DetGood (Br : ℝ) (hBr : 1 ≤ Br) (q : PairOn (N := N) 𝒢.S (X.gs W)) : Prop :=
  m.τ.σ = 1 ∨ ∀ x ∈ WalkFamilies.Xminus (X.pset Br hBr).T (X.gs W),
    GridMaps.SGoodCOn (S := (X.pset Br hBr).T) (m.ptGrid Br hBr).grid.X (pairConfig 𝒢.S q) x
      ((X.pset Br hBr).T.toDomSeq.sc x + 1)

-- the families are long sums of families of walks: a comparison must not unfold them
attribute [local irreducible] ActStep.IL ActStep.ωL ActStep.KL

/-- **`lem:pair-terms`(iii) at the step.** -/
theorem det_map (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {Br : ℝ} (hBr : 1 ≤ Br)
    (hWd : IsLocDomain 𝒢.S (n + 1) (X.gs W)) {q : PairOn (N := N) 𝒢.S (X.gs W)}
    (hq : q ∈ PairTerms.space hG (X.pset Br hBr) (X.gs W)) {q' : PairOn (N := N) 𝒢'.S (X'.gs (m.im W))}
    (hq' : q' ∈ PairTerms.space hG (X'.pset Br hBr) (X'.gs (m.im W))) (h : PairCorr 𝒢 𝒢' m.τ q q') (hgood : m.DetGood Br hBr q) :
    PairTerms.EdPair hG (X'.pset Br hBr) (X'.det Br hBr).ω (X'.det Br hBr).K (X'.det Br hBr).Sset (X'.gs (m.im W)) q' =
        PairTerms.EdPair hG (X.pset Br hBr) (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset (X.gs W) q ∧
      X'.Zd Br hBr (X'.gs (m.im W)) q' = X.Zd Br hBr (X.gs W) q := by
  have hW := Finset.Subset.refl W
  obtain rfl := m.eq_push hW h
  -- the families
  have hloc : m.E.W.WalkLocalityConcl m.E.W.inn.transportD m.E.W.inn.transportD
      ((X.pset Br hBr).Q G) ((X'.pset Br hBr).Q G) (X.det Br hBr).ω (X.det Br hBr).K (X'.det Br hBr).ω (X'.det Br hBr).K := by
    have h := locL_grid m.E.W X.A X'.A 𝒢.wide 𝒢'.wide (m.E.famL_map X.bs_sub X'.bs_sub (m.corr hW))
    exact h
  -- the bonds
  have hS : ∀ (c : LBond m.E.W.T) (hc : initialFine m.E.W.T c ∈ m.E.W.X), WGrid.bondEnd m.E.W.T c ∈ m.E.W.X →
      (m.E.W.lbMap c hc ∈ (X'.det Br hBr).Sset ↔ c ∈ (X.det Br hBr).Sset) := fun c hc hend => by
    have h1 := m.E.sbCorr_ends X.inner.sub X'.inner.sub (m.gs_sub hW) (m.gs_sub' hW) c hc hend
    rw [← X.bs_eq, ← X'.bs_eq] at h1
    exact (mem_det_Sset X' Br hBr _).trans (h1.symm.trans (mem_det_Sset X Br hBr _).symm)
  exact PairTerms.pair_terms_iii hGc hconn (X.det Br hBr) (X := X.gs W) (m.gs_sub hW) hWd (m.ptGrid Br hBr) (X'.det Br hBr)
    (X' := X'.gs (m.im W)) (m.gs_sub' hW) (isCubeUnion_gset 𝒢'.step.lt_k _) m.E.image_gfine hloc hS hq hq' hgood

end StepMap

/-- **`thm:small-field-step`(ii), the terms in a region.** Let `m` be a grid map `τ` between two steps with the same numbers on a
polymer `W ⊆ Λ`, with `τ(W) ⊆ Λ'` and with corresponding terms of the old action, and let `q` be a pair of the space of `W` and `q'` its
transport, both arguments of the classes of the old terms. Then `q'` belongs to the space of `τ(W)`; the sum of the terms `𝐄^{(n+1)}(W, q, z)` over the points `z` of `T^{(n+1)}` in `W`
is the sum of the three terms of the second step at `(τ(W), q')`; and the terms of the families of the two steps agree. -/
theorem new_terms_region {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (X' : FluctStep 𝔫 𝒢' 𝒞')
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (m : StepMap X X' 𝒱 W), (scaleGrid 𝒢.S (n + 1)).Conn W →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ q U A' → PairArgs 𝒢.OD 𝒞.T (X.gs W) q U →
      ∀ q' : PairOn (N := N) 𝒢'.S (X'.gs (m.im W)), PairCorr 𝒢 𝒢' m.τ q q' → ArgsCarried 𝒞' m.τ (X'.gs (m.im W)) q U → m.PairGood q → m.DetGood Br hBr q →
      q' ∈ pairSpace₂ (𝒢'.Q.withBr Br hBr) (n + 1) (X'.gs (m.im W)) a₀ a₁ ∧
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ X.gs W), X.newE 𝒱 Br hBr (X.gs W) q z =
        X'.stepSum 𝒱 Br hBr (X'.gs (m.im W)) q' ∧
      ∀ z z', X'.newE 𝒱 Br hBr (X'.gs (m.im W)) q' z' = X.newE 𝒱 Br hBr (X.gs W) q z := by
  obtain ⟨c₀, hc₀, r, hr, H₂⟩ := det_terms hG hGc hconn hN R₀ hR₀
  obtain ⟨γ₀, hγ₀, H₁⟩ := activity_locality hG hGc hconn R₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, min γ₀ (Real.log (1 + r) / 3), lt_min hγ₀ (div_pos (Real.log_pos (by linarith only [hr.pos])) (by norm_num)), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒢' 𝒞 𝒞' X X' 𝒱 hc hγ hϱ hM W m hWc Br hBr hQ a₀ a₁ hR q U A' hrep ha q' hqq hca hgood hgoodD
  have hq : q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ := ⟨U, A', hrep⟩
  have hR' : X'.SpaceRadii Br a₀ a₁ :=
    ⟨hR.pos₀, hR.pos₁, by rw [StepGrid.L_same 𝒢 𝒢', StepGrid.mM_same 𝒢 𝒢']; exact hR.sum, hR.seven, hR.three, hR.five⟩
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hj' : n + 1 ≤ 𝒢'.S.k := 𝒢'.step.lt_k
  have hW := Finset.Subset.refl W
  have hγr := hγ.trans (min_le_right _ _)
  obtain ⟨hq'm, -, hEp⟩ := H₁ X X' 𝒱 (hγ.trans (min_le_left _ _)) hϱ hM m hBr hQ hR q U A' hrep ha q' hqq hca hgood
  have hWd : IsLocDomain 𝒢.S (n + 1) (X.gs W) := isLocDomain_gset hj hWc
  have hWd' : IsLocDomain 𝒢'.S (n + 1) (X'.gs (m.im W)) := isLocDomain_gset hj' ((m.im_conn hW).2 hWc)
  have hWn : W.Nonempty := by
    exact hWc.nonempty
  -- a point of `T^{(n+1)}` in a union of cubes: the centre of a cube
  have hpt : ∀ (𝒦 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (Z : Finset (scaleGrid 𝒦.S (n + 1)).Idx),
      Z.Nonempty → (gset 𝒦.S (n + 1) Z).Nonempty := fun 𝒦 Z ⟨c, hc⟩ =>
    ⟨_, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒦.S (n + 1) c⟩⟩
  obtain ⟨-, -, d₁, -⟩ := H₂ X hc hγr hBr hR _ (m.gs_sub hW) hWd (hpt 𝒢 W hWn)
  obtain ⟨-, -, d₂, -⟩ := H₂ X' hc hγr hBr hR' _ (m.gs_sub' hW) hWd' (hpt 𝒢' _ (hWn.image _))
  obtain ⟨hE, hZ⟩ := m.det_map hGc hconn hBr hWd (X.space_sub hBr hR hr hγr _ hq) (X'.space_sub hBr hR' hr hγr _ hq'm) hqq hgoodD
  have hsum : X'.stepSum 𝒱 Br hBr (X'.gs (m.im W)) q' = X.stepSum 𝒱 Br hBr (X.gs W) q := by
    unfold FluctStep.stepSum
    rw [X.Et_gs 𝒱 m.sub, X'.Et_gs 𝒱 (m.im_sub hW), hEp, d₁ q hq, d₂ q' hq'm, hE, hZ]
  refine ⟨hq'm, ?_, fun z z' => ?_⟩
  · have hfin : (𝒢.S.TL (n + 1) ∩ X.gs W).Finite := (𝒢.S.finite_TL hj).inter_of_left _
    have hne : (𝒢.S.TL (n + 1) ∩ X.gs W).Nonempty := by
      obtain ⟨c, hc⟩ := hWn
      exact ⟨_, refSite_mem_TL 𝒢.S (n + 1) c, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒢.S (n + 1) c⟩⟩
    have h0 : (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Nat.cast_ne_zero.2 ((ncard_pos hfin).2 hne).ne')
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hsum]
    show ∑ _z ∈ hfin.toFinset, (((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) : ℂ)⁻¹ * X.stepSum 𝒱 Br hBr (X.gs W) q = _
    rw [Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, nsmul_eq_mul, ← mul_assoc, ← Complex.ofReal_natCast,
      mul_inv_cancel₀ h0, one_mul]
  · unfold FluctStep.newE
    rw [hsum, show (𝒢'.S.TL (n + 1) ∩ X'.gs (m.im W)).ncard = (𝒢.S.TL (n + 1) ∩ X.gs W).ncard from m.D.ncard_TL]

end WalkFamilies
end CoreLean

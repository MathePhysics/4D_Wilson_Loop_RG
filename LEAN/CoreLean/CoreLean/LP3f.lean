module

public import CoreLean.WalkProductSetup
public import CoreLean.P3B15
public import CoreLean.LP3d
public import CoreLean.LP3e

@[expose] public section

/-! # `lem:layer-pair`(iii), LP3f: the chains of `Y^{∼−2}`

In the setting of `lem:layer-pair`, let `U'` be in the axial gauge (`IsAxialGauge S U'`) and `F = U'|_Y`. A site `x` of
`Y^{∼−2}` lies in the block `Δ(y)` of a point of a layer of both sequences, and `Δ(y) ⊂ Y^{∼−1} ⊂ Y` (LP3d); so `F`
agrees with `U'` on the bonds of the block, and
* `W(y, x) = id` for `F` (`blockChainTransport_restrict_one`, LP3b);
* if `F^u` is in the axial gauge of `𝖲_Y`, `u ∈ G` and `u` fixes the determining set, then `u(x) = id`
  (`gauge_one_of_tildeNeg_two`, LP3c).
* `minimal_gauge_rel`: two minimal configurations of a supported orbit differ by a transformation fixing the
  determining set (the first part of the proof of `RetainedSupportedMinimalOrbitAt.axial_minimum_unique`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- Two minimal configurations of a supported orbit differ by a transformation with values in `G` which fixes the
determining set. -/
theorem minimal_gauge_rel {hG : G.LieInput} {S : SeqDom} {W : Set Fine[S]} {V : LBond S → GLN} {aV0 α : ℝ}
    (hOrbit : RetainedSupportedMinimalOrbitAt hG S W V aV0 α) {X₁ X₂ : SupportedConfig S W N}
    (h₁ : SupportedMinimalField S hG W aV0 V X₁) (h₂ : SupportedMinimalField S hG W aV0 V X₂) :
    ∃ u : Fine[S] → GLN, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ gaugeSupportedConfig S W u X₁ = X₂ := by
  obtain ⟨X, _, _, hRep, hCrit⟩ := hOrbit
  obtain ⟨u₁, hu₁, hFix₁, he₁⟩ := (hRep X₁).mp ⟨h₁.1, h₁.2.1, hCrit X₁ h₁⟩
  obtain ⟨u₂, hu₂, hFix₂, he₂⟩ := (hRep X₂).mp ⟨h₂.1, h₂.2.1, hCrit X₂ h₂⟩
  let u (x : Fine[S]) := u₂ x * (u₁ x)⁻¹
  refine ⟨u, fun x => G.carrier.mul_mem (hu₂ x) (G.carrier.inv_mem (hu₁ x)), fun p => ?_, ?_⟩
  · simp only [u, hFix₂ p, hFix₁ p, inv_one, mul_one]
  · funext b
    rw [he₁, he₂]
    let F := supportedConfigValue S W X
    change ((supportedConfigValue S W (restrictSupport S W (F.gauge u₁))).gauge u) b.val.1 b.val.2 =
      (F.gauge u₂) b.val.1 b.val.2
    simp only [Config.gauge]
    rw [show supportedConfigValue S W (restrictSupport S W (F.gauge u₁)) b.val.1 b.val.2 =
      (F.gauge u₁) b.val.1 b.val.2 from support_config_value_on S W _ _ _ b.property]
    simp only [Config.gauge, u, mul_inv_rev, inv_inv]
    group

/-- `chainTransport_one_of_axial` with the axial gauge assumed on the block only. -/
theorem chainTransport_one_of_blockAxial (S : SeqDom) (V U' : Cfg[S]) (p : BPt S)
    (hAx : ∀ j < p.val.1, ∀ z : Site (nn (hS S) S.mT S.k (j + 1)), levelPoint S (j + 1) z ∈ S.Δy p.val → ∀ x,
      blockTransport .mean (averaged S U' j) (up (hS S) S.mT S.k j z) (hS S) x = 1)
    (hAg : AgreesOnDeterminingBlock S p 0 V U') (x : Fine[S]) (hx : levelPoint S 0 x ∈ S.Δy p.val) :
    ∀ r (hr : 0 + r ≤ p.val.1), RetainedChainTransport.chainTransport S .mean V 0 x r (hr.trans p.property.1) = 1 := by
  have hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := fun j hj =>
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hlt : 0 + r < p.val.1 := by omega
    have hz : levelPoint S (0 + r) (RetainedInteriorParentChain.chainSite S 0 x r) ∈ S.Δy p.val :=
      chainSite_mem_block S p 0 x hx r hlt.le
    have hpar := parent_mem_determining_block S p hlt _ hz
    simp only [RetainedChainTransport.chainTransport]
    rw [ih hlt.le, mul_one, averaged_transport_congr_on_determining_block S .mean p hSize hAg hlt _ hpar]
    exact hAx (0 + r) hlt _ hpar _

section Setting

variable {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S)
  (hn : n < S.k) (hS2 : S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
  (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (Y : Set (Tor (ellT S.L S.mT)))

include hS2 hM

/-- **The block of a site of `Y^{∼−2}` in the support lies in the support**: a block of a layer of positive index lies in
`Ω₁`, and a block of the layer `0` is a point. -/
theorem block_mem_support {Ys : Set (Tor (ellT S.L S.mT))} (hYs : LayerSupport S Y Ys) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    ∀ x : Fine[S], S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y → S.ef x ∈ Ys →
      ∀ z : Fine[S], S.ef z ∈ S.Δy (determiningBlockOfFine TY x).val → S.ef z ∈ Ys := by
  intro SY TY x hx hxs z hz
  obtain ⟨-, hblk, hdet⟩ := block_of_tildeNeg_two S n Q hn hS2 h27 hmc hM Y x hx
  have hxp : S.ef x ∈ S.Δy (determiningBlockOfFine TY x).val := mem_determiningBlockOfFine TY x
  set p := (determiningBlockOfFine TY x).val with hpdef
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hΓ : p.2 ∈ S.Γ p.1 := hdet.2
  rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
  · have hq : S.ef (crd S 0 p.2) = p.2 := LayerBump.ef_crd0 (S := S) (h0 ▸ hΓ.1.2)
    have key : ∀ w : Fine[S], S.ef w ∈ S.Δy p → w = crd S 0 p.2 := fun w hw => by
      have h1 : dist (S.ef w) p.2 ≤ sp S.L S.k p.1 / 2 := S.mem_Δ_dist hw
      have h2 : dist (S.ef w) (S.ef (crd S 0 p.2)) = (Blocks.dinf w (crd S 0 p.2) : ℝ) * a0 S := by
        rw [dist_eq_norm]
        change ‖emb S.L S.k S.mT w - emb S.L S.k S.mT (crd S 0 p.2)‖ = _
        rw [norm_emb_sub S.Lpos (N0_eq S)]
      have h3 : sp S.L S.k p.1 = a0 S := by rw [h0]; simp only [sp, a0, pow_zero, one_mul]
      rw [← hq, h2, h3] at h1
      have h4 := a0_pos S
      have h5 : (Blocks.dinf w (crd S 0 p.2) : ℝ) < 1 := by
        by_contra hge
        have := mul_le_mul_of_nonneg_right (not_lt.1 hge) h4.le
        linarith only [this, h1, h4]
      have h6 : Blocks.dinf w (crd S 0 p.2) = 0 := by
        have : Blocks.dinf w (crd S 0 p.2) < 1 := by exact_mod_cast h5
        omega
      exact SFBounds.eq_of_dinf_zero (S := S) h6
    rw [key z hz, ← key x hxp]; exact hxs
  · exact hYs.mem_of_omega hpos (tildeNeg_subset S hs hMpos hp Y (hblk _ hz))
      (S.Δ_subset_Ω hdet.1 hΓ.1.2 hΓ.1.1 ((S.mem_Δy.mp hz).1))

/-- The block of a site of `Y^{∼−2}`, as a determining point of the given sequence, on whose bonds `U'|_Y` agrees with
`U'`. -/
theorem restrict_agrees_of_tildeNeg_two {Ys : Set (Tor (ellT S.L S.mT))} (hYs : LayerSupport S Y Ys) (U' : Cfg[S]) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ x : Fine[S], S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y → S.ef x ∈ Ys →
      ∃ hdet : (determiningBlockOfFine TY x).val ∈ S.detSet,
        AgreesOnDeterminingBlock S ⟨(determiningBlockOfFine TY x).val, hdet⟩ 0
          (supportedConfigValue TY Yf (restrictSupport TY Yf U')) U' := by
  intro SY TY Yf x hx hxs
  obtain ⟨-, -, hdet⟩ := block_of_tildeNeg_two S n Q hn hS2 h27 hmc hM Y x hx
  have hblk := block_mem_support S n Q hn hS2 h27 hmc hM Y hYs x hx hxs
  refine ⟨hdet, fun μ z hz hz' => ?_⟩
  exact support_config_value_on TY Yf U' μ z ⟨hblk _ hz, hblk _ hz'⟩

/-- **`W(y, x) = id` for `U'|_Y` at the sites of `Y^{∼−2}`.** -/
theorem blockChainTransport_restrict_one {Ys : Set (Tor (ellT S.L S.mT))} (hYs : LayerSupport S Y Ys)
    (U' : Cfg[S]) (hAx : IsAxialGauge S U') :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ x : Fine[S], S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y → S.ef x ∈ Ys →
      blockChainTransport TY (supportedConfigValue TY Yf (restrictSupport TY Yf U')) x = 1 := by
  intro SY TY Yf x hx hxs
  obtain ⟨hdet, hAg⟩ := restrict_agrees_of_tildeNeg_two S n Q hn hS2 h27 hmc hM Y hYs U' x hx hxs
  set p := determiningBlockOfFine TY x with hpdef
  let p' : BPt S := ⟨p.val, hdet⟩
  have hx0 : levelPoint TY 0 x ∈ TY.Δy p.val := mem_determiningBlockOfFine TY x
  have hAg' : AgreesOnDeterminingBlock TY p 0 (supportedConfigValue TY Yf (restrictSupport TY Yf U')) U' := hAg
  exact chainTransport_one_of_blockAxial TY _ U' p (fun j hj z hz y => hAx p' j hj z hz y) hAg' x hx0
    p.val.1 (by rw [Nat.zero_add])

/-- **`u = id` at the sites of `Y^{∼−2}`.** -/
theorem gauge_one_of_tildeNeg_two {Ys : Set (Tor (ellT S.L S.mT))} (hYs : LayerSupport S Y Ys)
    (U' : Cfg[S]) (hAx : IsAxialGauge S U') :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    let F := supportedConfigValue TY Yf (restrictSupport TY Yf U')
    AxialTransportData G TY .mean F → ∀ u : Fine[TY] → GLN, (∀ x, u x ∈ G.carrier) → FixesDetermining TY u →
      IsAxialGauge TY (F.gauge u) →
    ∀ x : Fine[S], S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y → S.ef x ∈ Ys → u x = 1 := by
  intro SY TY Yf F hF u hu hfix hAxu x hx hxs
  obtain ⟨hdet, hAg⟩ := restrict_agrees_of_tildeNeg_two S n Q hn hS2 h27 hmc hM Y hYs U' x hx hxs
  set p := determiningBlockOfFine TY x with hpdef
  let p' : BPt S := ⟨p.val, hdet⟩
  have hSize : ∀ j < p'.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := fun j hj =>
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p'.property.1))
  refine gauge_one_on_block_fine TY F hF u hu hfix p (fun j hj z hz y => ?_) (fun j hj z hz y => hAxu p j hj z hz y)
    x (mem_determiningBlockOfFine TY x)
  have h := averaged_transport_congr_on_determining_block S .mean p' hSize hAg hj z hz y
  exact h.trans (hAx p' j hj z hz y)

end Setting

end RetainedSmallField
end CoreLean

end

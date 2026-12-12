import CoreLean.LIIo

/-! # `lem:layer-pair`(ii), LIIp: the transports of the transformed configuration on a support

For a configuration `X` on a support with the collar, with the transport data, and a gauge transformation `k` with
values in `G` on the support: `W_{X^k}(y, x) = k̄(x)W_X(y, x)k(x)⁻¹` at every site. On a block of a layer `≥ 1` all the
sites lie in the support (`block_mem_domain`), where `X^k` is `X` transformed by `k' = k` on the support and `id` off it
(`chainTransport_congr_block`), and `blockChainTransport_gauge` applies, the centre of the block lying in the support;
on a block of the layer `0` the block is the site itself, `W = id` and `k̄(x) = k(x)`.
* `layer_zero_site`, `W_supportGauge`. -/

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
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)

private theorem cell_self'' (S : SeqDom) (j : ℕ) (x : Tor (ellT S.L S.mT)) :
    x ∈ Δ S.L S.k S.mT j x := by
  rw [Δ, mem_cell, sub_self, norm_zero]
  exact div_nonneg (Lattices.sp_pos S.Lpos _).le (by norm_num)

/-- A determining block of the layer `0` is its point: the site is the centre. -/
theorem layer_zero_site (T : SeqDom) (x : Fine[T]) (h0 : (determiningBlockOfFine T x).val.1 = 0) :
    x = crd T 0 (determiningBlockOfFine T x).val.2 := by
  set p := determiningBlockOfFine T x
  have hx : T.ef x ∈ T.Δy p.val := mem_determiningBlockOfFine T x
  have hx' := T.mem_Δy.mp hx
  rw [h0] at hx'
  obtain ⟨y, -, huniq⟩ := T.unique_cell (Nat.zero_le T.k) hx'.2
  have h1 := huniq p.val.2 ⟨h0 ▸ p.property.2.1.2, hx'.1⟩
  have h2 := huniq (T.ef x) ⟨hx'.2, cell_self'' T 0 _⟩
  have hp : p.val.2 = T.ef x := h1.trans h2.symm
  rw [hp]
  exact (crd_zero_emb T x).symm

/-- **`W_{X^k} = k̄W_Xk⁻¹` on a support.** -/
theorem W_supportGauge (T : SeqDom) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM) (W : Set Fine[T]) (hW : SupportCollar T W)
    (X : SupportedConfig T W N) (hX : AxialTransportData G T .mean (supportedConfigValue T W X))
    (k : Fine[T] → GLN) (hk : ∀ x ∈ W, k x ∈ G.carrier) (x : Fine[T]) :
    blockChainTransport T (supportedConfigValue T W (supportGauge X k)) x =
      blockConst T k x * blockChainTransport T (supportedConfigValue T W X) x * (k x)⁻¹ := by
  classical
  set p := determiningBlockOfFine T x with hpdef
  have hx : levelPoint T 0 x ∈ T.Δy p.val := mem_determiningBlockOfFine T x
  rcases Nat.eq_zero_or_pos p.val.1 with h0 | hpos
  · have hxc := layer_zero_site T x h0
    have h1 : ∀ F : Config N (SequenceAverages.N0 T), blockChainTransport T F x = 1 := fun F => by
      rw [hxc]; exact blockChainTransport_det_one T F p
    have hk0 : blockConst T k x = k x := by
      unfold blockConst; rw [← hpdef, ← hxc]
    rw [h1, h1, hk0, mul_one, mul_inv_cancel]
  · obtain ⟨d, hd⟩ : ∃ d, p.val.1 = d + 1 := ⟨p.val.1 - 1, by omega⟩
    have hblock : ∀ z : Fine[T], T.ef z ∈ T.Δy p.val → z ∈ W := fun z hz =>
      (block_mem_domain T hRM hW p hd z hz).2
    let k' : Fine[T] → GLN := fun z => if z ∈ W then k z else 1
    have hk' : ∀ z, k' z ∈ G.carrier := fun z => by
      simp only [k']; split_ifs with h
      · exact hk z h
      · exact G.carrier.one_mem
    have hxW : x ∈ W := hblock x hx
    have hcen : crd T 0 p.val.2 ∈ W := by
      apply hblock
      have hc := determining_centre_mem T p
      rw [levelPoint_crd T p.property.1 p.property.2.1.2] at hc
      have he : T.ef (crd T 0 p.val.2) = p.val.2 :=
        LayerBump.ef_crd0 T (SFBounds.T_zero_of_mem T p.property.2.1.2)
      rw [he]; exact hc
    have hAg : 0 < p.val.1 → AgreesOnDeterminingBlock T p 0 (supportedConfigValue T W (supportGauge X k))
        ((supportedConfigValue T W X).gauge k') := by
      intro _ μ z hz hz'
      have hzW := hblock z hz
      have hz'W := hblock _ hz'
      have hb : z ∈ bondsOf W μ := ⟨hzW, hz'W⟩
      unfold supportGauge
      rw [support_config_value_on T W _ μ z hb]
      simp only [Config.gauge, k', if_pos hzW, if_pos hz'W]
    have hloc : blockChainTransport T (supportedConfigValue T W (supportGauge X k)) x =
        blockChainTransport T ((supportedConfigValue T W X).gauge k') x :=
      chainTransport_congr_block T _ _ p hAg x hx p.val.1 (by rw [Nat.zero_add])
    rw [hloc, blockChainTransport_gauge T _ hX k' hk' x]
    have e1 : k' x = k x := if_pos hxW
    have e2 : blockConst T k' x = blockConst T k x := by
      unfold blockConst; rw [← hpdef]; exact if_pos hcen
    rw [e1, e2]

end RetainedSmallField
end CoreLean

end

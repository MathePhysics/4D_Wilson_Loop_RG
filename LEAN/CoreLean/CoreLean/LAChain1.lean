module

public import CoreLean.LayerPairMainStatement
public import CoreLean.LAWpp2
public import CoreLean.P3B24c

@[expose] public section

/-! # The transport `W(y, x)` along the chain of a site under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the transport `blockChainTransport` of the
transformation of a cube (`cubeTheta`) is carried by the grid map. For the minimal sequences `M`, `M'` of corresponding
sets and configurations `U`, `U'` which agree at corresponding sites of a box about a site `x` of `X̂`, the transport of
`U'` at `τ(x)` is that of `U` at `x`:
* the reblocking of the base changes neither the chains nor the transports (`reblock_blockChainTransport`), so the
  statement is one about the reblocked sequences `A`, `A'` of `LAWpp2`;
* each factor of the chain is the transport from the parent (`chainTransport_succ_eq`, the point of the chain being the
  parent coordinate, `chainPoint_eq_parentCoordinate`);
* one step up the chain: the parents of corresponding sites correspond and the transports from them agree
  (`chainStep_map`, the argument of `admissibleTransformationWith_map`);
* the two chains have the same length, the scale of the determining block (`determiningBlock_map`).
* `reblock_chainSite`, `reblock_chainTransport`, `reblock_blockChainTransport`, `chainPoint_eq_parentCoordinate`,
  `chainTransport_succ_eq`, `chainTransport_congr`, `chainStep_map`, `blockChainTransport_map`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative LevelsBridge RelativeAverage AxialReference RetainedInteriorParentChain
  RetainedChainTransport

variable {N : ℕ}

section Reblock

variable (S : SeqDom) {m₀ : ℕ} (hm₀ : m₀ ≤ S.mM) (hC : RetainedBaseCells S m₀)

/-- The reblocking of the base does not change the chains. -/
lemma reblock_chainSite (m : ℕ) (z : Site (nn (hS S) S.mT S.k m)) (r : ℕ) :
    chainSite (retainedBaseReblock S m₀ hm₀ hC) m z r = chainSite S m z r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [chainSite]; rw [ih]; rfl

/-- The reblocking of the base does not change the transports along the chains. -/
lemma reblock_chainTransport (V : Config N (SequenceAverages.N0 S)) (m : ℕ) (z : Site (nn (hS S) S.mT S.k m))
    (r : ℕ) (hr : m + r ≤ S.k) :
    chainTransport (retainedBaseReblock S m₀ hm₀ hC) .mean V m z r hr = chainTransport S .mean V m z r hr := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [chainTransport]
    refine congrArg₂ (· * ·) ?_ (ih _)
    rw [reblock_chainSite S hm₀ hC m z r]
    rfl

/-- The reblocking of the base does not change `W(y, x)`. -/
lemma reblock_blockChainTransport (V : Config N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
    blockChainTransport (retainedBaseReblock S m₀ hm₀ hC) V x = blockChainTransport S V x := by
  unfold blockChainTransport
  exact (reblock_chainTransport S hm₀ hC V 0 x _ _).trans rfl

end Reblock

/-- The point of the chain at a site is its parent coordinate. -/
lemma chainPoint_eq_parentCoordinate (S : SeqDom) {j : ℕ} (hj : j < S.k) (x : Site (nn (hS S) S.mT S.k j)) :
    chainPoint S hj x = parentCoordinate S j x := by
  unfold parentCoordinate
  rw [dif_pos hj]
  rfl

/-- **One step of the chain is the transport from the parent.** -/
lemma chainTransport_succ_eq (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (m : ℕ)
    (x : Site (nn (hS S) S.mT S.k m)) (r : ℕ) (hr : m + (r + 1) ≤ S.k) :
    chainTransport S .mean U m x (r + 1) hr =
      transportFromParent S .mean U (m + r) (chainSite S m x r) * chainTransport S .mean U m x r (by omega) := by
  simp only [chainTransport]
  rw [chainPoint_eq_parentCoordinate]
  rfl

/-- The transport along a chain depends on its length only through its value. -/
lemma chainTransport_congr (S : SeqDom) (t : TransportRule) (U : Config N (SequenceAverages.N0 S)) (m : ℕ)
    (x : Site (nn (hS S) S.mT S.k m)) {r r' : ℕ} (e : r = r') (hr : m + r ≤ S.k) (hr' : m + r' ≤ S.k) :
    chainTransport S t U m x r hr = chainTransport S t U m x r' hr' := by
  subst e
  rfl

namespace WGrid

variable (G : WGrid) {m₁ mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT)
  (hmc' : mc ≤ G.T'.mT) (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : m₁ ≤ mc)

local notation "M" => minimalSeq G.T m₁ mc Z m hm hmc
local notation "M'" => minimalSeq G.T' m₁ mc Z' m hm' hmc'
local notation "A" => retainedBaseReblock (minimalSeq G.T m₁ mc Z m hm hmc) m₁ hm₁ (retained_base_cells hm₁)
local notation "A'" => retainedBaseReblock (minimalSeq G.T' m₁ mc Z' m hm' hmc') m₁ hm₁
  (retained_base_cells hm₁)

/-- **One step up the chain under the grid map**: for corresponding sites `y`, `y'` of the level `j < m` whose fine
sites lie at an offset `w` from `x`, `|w| ≤ (2h + 1)^j`, for `σ = 1` or the average good at the parent, the fine sites of the parents lie at an offset `w'` from `x`,
`|w'| ≤ (2h + 1)^(j + 1)`, and correspond, and the transports from the parents agree. -/
theorem chainStep_map [NeZero N] (hmM : m ≤ G.T.mM + G.n + 1)
    (U : Config N (SequenceAverages.N0 (A))) (U' : Config N (SequenceAverages.N0 (A')))
    (x : Site (SequenceAverages.N0 G.T)) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) →
      ofs x w ∈ G.X ∧ ∀ ν, U' (G.τ.σ ν) (G.τ.map (ofs x w)) = U ν (ofs x w))
    (hRN : 2 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 2 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {j : ℕ} (hjm : j < m)
    (hRj : (((2 * hS (A) + 1) ^ (j + 1) : ℕ) : ℤ) + (radL (hS (A)) j (4 * hS (A) + 1) : ℤ) ≤ (R : ℤ))
    (y : Site (nn (hS (A)) (A).mT (A).k j)) (y' : Site (nn (hS (A')) (A').mT (A').k j)) (w : Fin 4 → ℤ)
    (hyw : upN (hS (A)) (A).mT (A).k j y = ofs x w) (hwb : ∀ i, |w i| ≤ (((2 * hS (A) + 1) ^ j : ℕ) : ℤ))
    (hyy' : upN (hS (A')) (A').mT (A').k j y' = G.τ.map (upN (hS (A)) (A).mT (A).k j y))
    (hg : G.τ.σ = 1 ∨ GoodAt (averaged (A) U j) (up (hS (A)) (A).mT (A).k j (parent (A) j y)) (hS (A))) :
    ∃ w' : Fin 4 → ℤ, (∀ i, |w' i| ≤ (((2 * hS (A) + 1) ^ (j + 1) : ℕ) : ℤ)) ∧
      upN (hS (A)) (A).mT (A).k (j + 1) (parent (A) j y) = ofs x w' ∧
      upN (hS (A')) (A').mT (A').k (j + 1) (parent (A') j y') =
        G.τ.map (upN (hS (A)) (A).mT (A).k (j + 1) (parent (A) j y)) ∧
      transportFromParent (A') .mean U' j y' = transportFromParent (A) .mean U j y := by
  classical
  have hhh : hS (A') = hS (A) := G.hS_eq
  have hk : (A').k = (A).k := G.hk
  have hmk : m ≤ (A).k := hm
  have hR0 : (0 : ℤ) ≤ (R : ℤ) := Int.natCast_nonneg _
  -- the boxes about the sites at the offsets `w` from `x`
  have hsmall : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) →
      (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) ∧ ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) :=
    fun w hw => ⟨fun i => by have := hw i; omega, fun i => by have := hw i; omega⟩
  have hxX : x ∈ G.X := by
    have hb := (hbox 0 fun i => by rw [Pi.zero_apply, abs_zero]; exact hR0).1
    rwa [GridMaps.ofs_zero] at hb
  have hmapw : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) → G.τ.map (ofs x w) = ofs (G.τ.map x) (w ∘ G.τ.σ.symm) :=
    fun w hw => G.τ.map_ofs hxX (hbox w hw).1 (hsmall w hw).1 (hsmall w hw).2
  -- configurations agreeing about a site at an offset `w₀` from `x`
  have hagree : ∀ (w₀ : Fin 4 → ℤ) (r : ℕ), (∀ i, |w₀ i| + (r : ℤ) ≤ (R : ℤ)) →
      AgreeP G.τ.σ U U' (ofs x w₀) (G.τ.map (ofs x w₀)) r := by
    intro w₀ r hw
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg _
    have hw0 : ∀ i, |w₀ i| ≤ (R : ℤ) := fun i => by have := hw i; linarith only [this, hr0]
    have hw00 := hw 0
    have ha00 := abs_nonneg (w₀ 0)
    intro u hu ν
    have hb := hbox (w₀ + u) fun i => by
      rw [Pi.add_apply]
      have := abs_add_le (w₀ i) (u i)
      have := hw i
      have := hu i
      omega
    rw [← ofs_ofs] at hb
    have e := G.τ.map_ofs (hbox w₀ hw0).1 hb.1 (fun i => by have := hu i; linarith only [this, hw00, ha00, hRN])
      (fun i => by have := hu i; linarith only [this, hw00, ha00, hRN'])
    exact (congrArg (U' (G.τ.σ ν)) e.symm).trans ((hb.2 ν).trans (congrArg (U ν) (ofs_ofs x w₀ u).symm))
  have hjk : j < (A).k := by omega
  have hjk' : j < (A').k := by rw [hk]; exact hjk
  -- the parent of `y` and the offset of `y` in its block
  set q := parentCoordinate (A) j y with hqdef
  have hy := parentCoordinate_eq_ofs (A) hjk y
  set z := parent (A) j y with hzdef
  set o : Fin 4 → ℤ := fun σ => (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) * offP (hS (A)) q σ with hodef
  have hupy : upN (hS (A)) (A).mT (A).k j y = ofs (upN (hS (A)) (A).mT (A).k (j + 1) z) o := by
    conv_lhs => rw [hy]
    rw [upN_ofs _ _ _ j hjk.le]
    rfl
  -- the fine site of the parent: at the offset `w − o` from `x`
  have hs : upN (hS (A)) (A).mT (A).k (j + 1) z = ofs x (w - o) := by
    have e := congrArg (fun a => ofs a (-o)) hupy
    simp only [ofs_ofs, add_neg_cancel, GridMaps.ofs_zero] at e
    rw [← e, hyw, sub_eq_add_neg]
    exact ofs_ofs x w (-o)
  have hob : ∀ i, |o i| ≤ (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) * ((hS (A)) : ℤ) := fun i => by
    have hq := abs_offP_le (hS (A)) q i
    have hP0 : (0 : ℤ) ≤ (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) := Int.natCast_nonneg _
    show |(((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) * offP (hS (A)) q i| ≤ _
    rw [abs_mul, abs_of_nonneg hP0]
    exact mul_le_mul_of_nonneg_left hq hP0
  have hpow : (((2 * (hS (A)) + 1) ^ (j + 1) : ℕ) : ℤ) =
      (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) * (2 * ((hS (A)) : ℤ) + 1) := by push_cast; ring
  have hwo : ∀ i, |(w - o) i| ≤ (((2 * (hS (A)) + 1) ^ (j + 1) : ℕ) : ℤ) := fun i => by
    rw [Pi.sub_apply, hpow]
    have h1 := abs_sub (w i) (o i)
    have h2 := hwb i
    have h3 := hob i
    have hP0 : (0 : ℤ) ≤ (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) := Int.natCast_nonneg _
    have h4 : (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) * (2 * ((hS (A)) : ℤ) + 1) =
        (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) + 2 * ((((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) * ((hS (A)) : ℤ)) := by ring
    rw [h4]
    have h5 : (0 : ℤ) ≤ (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) * ((hS (A)) : ℤ) := mul_nonneg hP0 (Int.natCast_nonneg _)
    linarith only [h1, h2, h3, h5]
  have hrad0 : (0 : ℤ) ≤ (radL (hS (A)) j (4 * (hS (A)) + 1) : ℤ) := Int.natCast_nonneg _
  have hwoR : ∀ i, |(w - o) i| ≤ (R : ℤ) := fun i => by have := hwo i; omega
  have hwR : ∀ i, |w i| ≤ (R : ℤ) := fun i => by
    have h1 := hwb i
    have hPj : (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) ≤ (((2 * (hS (A)) + 1) ^ (j + 1) : ℕ) : ℤ) := by
      rw [hpow]
      have hP0 : (0 : ℤ) ≤ (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) := Int.natCast_nonneg _
      have h0 : (0 : ℤ) ≤ (((2 * (hS (A)) + 1) ^ j : ℕ) : ℤ) * (2 * ((hS (A)) : ℤ)) :=
        mul_nonneg hP0 (by positivity)
      linarith only [h0]
    omega
  -- the image of the fine site of the parent
  have hτs : G.τ.map (upN (hS (A)) (A).mT (A).k (j + 1) z) =
      ofs (upN (hS (A')) (A').mT (A').k j y') ((-o) ∘ G.τ.σ.symm) := by
    rw [hyy', hyw, hs, hmapw _ hwoR, hmapw _ hwR, sub_eq_add_neg]
    exact (ofs_ofs (G.τ.map x) (w ∘ G.τ.σ.symm) ((-o) ∘ G.τ.σ.symm)).symm
  have hlat : InLat G.T.L (j + 1) (ofs x (w - o)) := by
    rw [← hs]; exact GridMaps.inLat_upN (A) (by omega) z
  have hlat' : InLat G.T'.L (j + 1) (G.τ.map (upN (hS (A)) (A).mT (A).k (j + 1) z)) := by
    rw [hs, hmapw _ hwoR]
    exact (G.inLat_ofs_iff (j := j + 1) (by omega) (by omega) (by rw [show G.T'.k = G.T.k from G.hk]; omega)
      hxX (w - o)).1 hlat
  set z' := crd (A') (j + 1) ((A').ef (G.τ.map (upN (hS (A)) (A).mT (A).k (j + 1) z))) with hz'def
  have hupz' : upN (hS (A')) (A').mT (A').k (j + 1) z' = G.τ.map (upN (hS (A)) (A).mT (A).k (j + 1) z) :=
    upN_crd (A') (j + 1) (by omega) _ hlat'
  -- `y'` is the child of `z'` at the offset of `y`
  set q' : Pts (hS (A')) := cast (congrArg Pts hhh).symm ((dirP G.τ.σ).ptsP q) with hq'def
  have hoff' : offP (hS (A')) q' = offP (hS (A)) q ∘ G.τ.σ.symm :=
    (offP_cast hhh.symm _).trans (((dirP G.τ.σ).offP_ptsP q).trans (dirP_intP _ _))
  have hy' : y' = ofs (up (hS (A')) (A').mT (A').k j z') (offP (hS (A')) q') := by
    refine PairTerms.upN_inj (S := A') hjk'.le ?_
    rw [upN_ofs _ _ _ j hjk'.le]
    show _ = ofs (upN (hS (A')) (A').mT (A').k (j + 1) z') _
    rw [hupz', hτs, ofs_ofs, hoff']
    have e : (fun σ => (((2 * hS (A') + 1) ^ j : ℕ) : ℤ) * (offP (hS (A)) q ∘ G.τ.σ.symm) σ) = o ∘ G.τ.σ.symm := by
      funext σ; rw [hhh]; rfl
    rw [e, show (-o) ∘ G.τ.σ.symm + o ∘ G.τ.σ.symm = 0 from funext fun i => neg_add_cancel _, GridMaps.ofs_zero]
  have hpar' : parent (A') j y' = z' := by rw [hy']; exact parent_of_child (A') hjk' z' _ (offP_inM _ _)
  have hpc' : parentCoordinate (A') j y' = q' := by rw [hy']; exact parentCoordinate_child (A') hjk' z' q'
  refine ⟨w - o, hwo, hs, by rw [hpar']; exact hupz', ?_⟩
  -- the transports from the parents agree
  show blockTransport .mean (averaged (A') U' j) (up (hS (A')) (A').mT (A').k j (parent (A') j y')) (hS (A'))
      (parentCoordinate (A') j y') =
    blockTransport .mean (averaged (A) U j) (up (hS (A)) (A).mT (A).k j z) (hS (A)) q
  rw [hpar', hpc']
  have hfine : AgreeP G.τ.σ U U' (upN (hS (A)) (A).mT (A).k j (up (hS (A)) (A).mT (A).k j z))
      (upN (hS (A')) (A').mT (A').k j (up (hS (A')) (A').mT (A').k j z')) (radL (hS (A)) j (4 * (hS (A)) + 1)) := by
    show AgreeP G.τ.σ U U' (upN (hS (A)) (A).mT (A).k (j + 1) z) (upN (hS (A')) (A').mT (A').k (j + 1) z') _
    rw [hupz', hs]
    exact hagree _ _ fun i => by have := hwo i; omega
  have hM := Mpow_agreeP₂ (σ := G.τ.σ) (hS (A)) (hS (A')) hhh (fun _ => True)
    (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U U' j (by omega) (by omega)
    _ _ (4 * hS (A) + 1) hfine
  exact trans_agreeP₂ (hS (A)) (hS (A')) hhh hM le_rfl hg q

include hm₁ in
/-- **The transport `W(y, x)` of corresponding minimal sequences is carried by the grid map**: for configurations
`U`, `U'` which agree at corresponding sites of the box of the radius `R` about `x ∈ X̂`, with `R` at least
`(2h + 1)^m` and the radii of the chain, `blockChainTransport M' U' (τ(x)) = blockChainTransport M U x`. -/
theorem blockChainTransport_map [NeZero N]
    (hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T m₁ mc Z i ⊆ G.X)
    (hmM : m ≤ G.T.mM + G.n + 1)
    (U : Config N (SequenceAverages.N0 (M))) (U' : Config N (SequenceAverages.N0 (M')))
    (x : Site (SequenceAverages.N0 G.T)) (R : ℕ)
    (hbox : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (R : ℤ)) →
      ofs x w ∈ G.X ∧ ∀ ν, U' (G.τ.σ ν) (G.τ.map (ofs x w)) = U ν (ofs x w))
    (hRm : (((2 * hS G.T + 1) ^ m : ℕ) : ℤ) ≤ (R : ℤ))
    (hRchain : ∀ j < m, (((2 * hS G.T + 1) ^ (j + 1) : ℕ) : ℤ) +
      (radL (hS G.T) j (4 * hS G.T + 1) : ℤ) ≤ (R : ℤ))
    (hRN : 2 * (R : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hRN' : 2 * (R : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hg : G.τ.σ = 1 ∨ AxGood (A) U) :
    blockChainTransport (M') U' (G.τ.map x) = blockChainTransport (M) U x := by
  refine ((reblock_blockChainTransport (M') hm₁ (retained_base_cells hm₁) U' (G.τ.map x)).symm.trans ?_).trans
    (reblock_blockChainTransport (M) hm₁ (retained_base_cells hm₁) U x)
  have hRchain' : ∀ j < m, (((2 * hS (A) + 1) ^ (j + 1) : ℕ) : ℤ) +
      (radL (hS (A)) j (4 * hS (A) + 1) : ℤ) ≤ (R : ℤ) := hRchain
  have hk : (A').k = (A).k := G.hk
  have hmk : m ≤ (A).k := hm
  -- the two chains have the same length
  have hJeq := (G.determiningBlock_map hm hm' hmc hmc' Z Z' hm₁ hΩ hΩX hmM x R (fun w hw => (hbox w hw).1) hRm).1
  have hJm : (determiningBlockOfFine (A) x).val.1 ≤ m := by
    by_contra hc
    have hcΩ : (determiningBlockOfFine (A) x).val.2 ∈
        (minimalSeq G.T m₁ mc Z m hm hmc).Ω (determiningBlockOfFine (A) x).val.1 :=
      (determiningBlockOfFine (A) x).property.2.1.1
    rw [minimalSeq_Ω_of_lt hm hmc (by omega)] at hcΩ
    exact hcΩ
  -- up the chain: corresponding sites and equal transports
  have gen : ∀ r, 0 + r ≤ (determiningBlockOfFine (A) x).val.1 → ∀ (hr : 0 + r ≤ (A).k) (hr' : 0 + r ≤ (A').k), ∃ w : Fin 4 → ℤ,
      (∀ i, |w i| ≤ (((2 * hS (A) + 1) ^ (0 + r) : ℕ) : ℤ)) ∧
      upN (hS (A)) (A).mT (A).k (0 + r) (chainSite (A) 0 x r) = ofs x w ∧
      upN (hS (A')) (A').mT (A').k (0 + r) (chainSite (A') 0 (G.τ.map x) r) =
        G.τ.map (upN (hS (A)) (A).mT (A).k (0 + r) (chainSite (A) 0 x r)) ∧
      chainTransport (A') .mean U' 0 (G.τ.map x) r hr' = chainTransport (A) .mean U 0 x r hr := by
    intro r
    induction r with
    | zero =>
      intro _ _ _
      exact ⟨0, fun i => by rw [Pi.zero_apply, abs_zero]; exact Int.natCast_nonneg _,
        by rw [GridMaps.ofs_zero]; rfl, rfl, rfl⟩
    | succ r ih =>
      intro hrm hr hr'
      obtain ⟨w, hwb, hyw, hyy', hct⟩ := ih (by omega) (by omega) (by omega)
      obtain ⟨w', hw', h1, h2, h3⟩ := G.chainStep_map hm hm' hmc hmc' Z Z' hm₁ hmM U U' x R hbox hRN hRN'
        (j := 0 + r) (by omega) (hRchain' _ (by omega)) (chainSite (A) 0 x r) (chainSite (A') 0 (G.τ.map x) r)
        w hyw hwb hyy' (hg.imp_right fun h => h (determiningBlockOfFine (A) x) (0 + r) (by omega) _
          (chainSite_mem_block (A) (determiningBlockOfFine (A) x) 0 x (mem_determiningBlockOfFine (A) x) (r + 1) hrm))
      refine ⟨w', hw', h1, h2, ?_⟩
      exact (chainTransport_succ_eq (A') U' 0 (G.τ.map x) r hr').trans
        ((congrArg₂ (· * ·) h3 hct).trans (chainTransport_succ_eq (A) U 0 x r hr).symm)
  unfold blockChainTransport
  obtain ⟨-, -, -, -, hfin⟩ := gen _ (Nat.zero_add _).le
    (by rw [Nat.zero_add]; exact (determiningBlockOfFine (A) x).property.1)
    (by rw [Nat.zero_add, hk]; exact (determiningBlockOfFine (A) x).property.1)
  exact (chainTransport_congr (A') .mean U' 0 (G.τ.map x) hJeq _ _).trans hfin

end WGrid
end GridMaps
end CoreLean

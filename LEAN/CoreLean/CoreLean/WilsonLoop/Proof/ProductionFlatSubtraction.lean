module

public import CoreLean.WilsonLoop.Proof.FullyDressed
public import CoreLean.WilsonLoop.Proof.TransportFlatSubtraction
import CoreLean.WilsonLoop.Proof.StepTransportMove

/-!
# The flat subtraction on the domain of the production — [WL] `eq:production-space`

The insertion `Y_W` of a group with one interval is split as `Y_W = c_W π(𝐔(I_W)) + Y^d_W`
([WL] `sec:small-field-map`, "The flat parts").  `InsertionGroup.exists_flatSubtraction_transport`
makes this subtraction on a set of pairs which contains the trivial pair and whose points are small
moves of gauge fields.  This file takes for this set the domain
`𝒟_W = ⋃_U 𝒮_j(U)|_{X^+_W}` of `eq:production-space`, the union over the real configurations `U`
of the step `j = j(W)` of a form, and proves these two properties for it.  One number `c_W` serves
all the sets of the union.

## Main definitions

* `FullDressedLoopForm.productionDomain`: the set `𝒟_W`, as a set of pairs.

## Main statements

* `FullDressedLoopForm.mem_productionDomain`: `𝒟_W` is the union of the sets `𝒮_j(U)|_{X^+_W}`.
* `FullDressedLoopForm.trivial_mem_productionDomain`: the trivial pair lies in `𝒟_W`, if the
  trivial configuration is a real configuration of the step.
* `TermGroup.exists_moves_of_mem_productionNbhd`: a pair of `𝒮_j(U)|_{X^+_W}` is one small move of
  `U` on the bonds of `X^+_W`.
* `TermGroup.norm_tprod_transport_le_of_mem_productionNbhd`: the links of such a pair along the
  intervals lie in the Zariski closure of `G`, and its transports have norm at most `e^{a r n(W)}`.
* `exists_flatSubtraction_on_productionSpace`: the flat subtraction on `𝒟_W`.

## Implementation notes

* `FullDressedLoopForm.productionSpace` consists of pairs with their outer variables.  The insertion
  `Y` here is a function of the pair alone, so its domain is the image of `productionSpace` under
  the first projection, `productionDomain`.
* The holomorphy is asked and proved on each set `𝒮_j(U)|_{X^+_W}` separately, as in the class
  (`FullDressedLoopForm.IsFullyDressed.holomorphicOn_insertion`); the covariance and the bounds are
  on the union.
* Of the form only the real configurations `realConf` are read.  The form is not assumed dressed,
  and `Y` is not assumed to be one of its insertions: the form may be given the subtracted insertion
  afterwards.
* The set `𝒟_W` is not the space of the step of [WL] `def:dressed-loop`(iii), which contains it and
  over which `eq:group-sup` and `cor:production-bound` take their suprema.  The bounds here are
  on `𝒟_W`.

## References

[WL] `def:dressed-loop`(iii), (vii), `eq:space-of-step`, `eq:production-space`,
`eq:covariance-law`, `eq:group-sup`, `lem:new-insertions`, `sec:small-field-map`,
`cor:production-bound`.
-/

@[expose] public section

open Finset Matrix.GeneralLinearGroup PiTensorProduct CoreLean.LatticePaths

open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {N k : ℕ} {G : GaugeGroup N} {κ : Type*} [DecidableEq κ]
  {γ : κ → List (Bond C.size)} {Λ : ℝ}

/-! ### The domain of the production of a group -/

/-- **A pair of `𝒮_j(U)|_{X^+_W}` is one small move of `U`** ([WL] `eq:space-of-step`,
`eq:production-space`): for `𝖺_j ≤ r`, `j = j(W)`, there is a list of moves, of one form `B` with
values in `𝔤^c` and `‖B‖ ≤ r L^{-j}`, such that `𝐔 = e^{iB}U` on the bonds of `X^+_W`.  This is the
presentation asked by `InsertionGroup.exists_flatSubtraction_transport`. -/
theorem TermGroup.exists_moves_of_mem_productionNbhd {hk : k ≤ C.k} (W : TermGroup C γ hk)
    {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {U : GField G C.size}
    {q : PairOn N (W.2.dependenceSet (8 * C.M))} (hq : q ∈ W.productionNbhd c bs U) {r : ℝ}
    (hr : (bs (W.1 + 1)).stepRadius ≤ r) :
    ∃ Bs : List (Form1 N C.size), ∀ b ∈ bondsIn (W.2.dependenceSet (8 * C.M)),
      (∀ B ∈ Bs, B b.1 b.2 ∈ G.lieC) ∧
      (Bs.map (fun B ↦ ‖B b.1 b.2‖)).sum ≤ r / C.L ^ ((W.1 : ℕ) + 1) ∧
      q.toConfig b.1 b.2 = (Bs.map (fun B ↦ expU (Complex.I • B b.1 b.2))).prod *
        U.toConfig b.1 b.2 := by
  obtain ⟨B, hB, hU⟩ := exists_transportMove_of_mem_stepNbhd hq hr
  refine ⟨[B], fun b hb ↦ ⟨by simpa using (hB b.1 b.2).1, by simpa using (hB b.1 b.2).2, ?_⟩⟩
  rw [PairOn.toConfig_of_mem q hb, hU ⟨b, hb⟩, List.map_singleton, List.prod_singleton]

/-- **The transports of a pair of `𝒮_j(U)|_{X^+_W}` along the intervals** ([WL]
`eq:production-space`, `eq:group-product`): for `𝖺_j ≤ r` and `2 c_π ≤ a`, the oriented links of the
pair on the intervals lie in the Zariski closure of `G`, and the tensor of the ordered products of
the extensions of the representations at these links has projective norm at most `e^{a r n(W)}`. -/
theorem TermGroup.norm_tprod_transport_le_of_mem_productionNbhd [CompactSpace G.carrier]
    {hk : k ≤ C.k} (W : TermGroup C γ hk) {c : DressedLoopConstants Λ}
    {bs : ℕ → DressedLoopBounds} {d : κ → ℕ} {π : ∀ i, UnitaryRep G (d i)}
    {T : ∀ i, (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hT : ∀ i (g : zariskiClosure G.carrier), T i g = (π i).extension g) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) (har : (bs (W.1 + 1)).stepRadius ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    {U : GField G C.size} {q : PairOn N (W.2.dependenceSet (8 * C.M))}
    (hq : q ∈ W.productionNbhd c bs U) :
    (∀ I ∈ W.2.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      q.toConfig.val b ∈ zariskiClosure G.carrier) ∧
    ‖⨂ₜ[ℂ] I : W.2.intervals,
        ((CyclicArc.elems (γ I.1.1) I.1.2).map fun b ↦ T I.1.1 (q.toConfig.val b)).prod‖ ≤
      Real.exp (a * r * #(W.2.traversals C.M)) :=
  let ⟨Bs, hBs⟩ := W.exists_moves_of_mem_productionNbhd hq har
  let hmove := fun I (hI : I ∈ W.2.intervals) b (hb : b ∈ CyclicArc.elems (γ I.1) I.2) ↦
    hBs _ (W.2.posCoord_mem_bondsIn_of_mem_elems (W.2.places_subset_of_mem hI) _ hb)
  W.2.norm_tprod_transport_le_of_extension_of_intervalMovesLE (W.1.isLt.trans_le hk)
    hT ha hr hπ U Bs (fun I hI b hb ↦ ⟨(hmove I hI b hb).1, (hmove I hI b hb).2.1⟩)
    fun I hI b hb ↦ (hmove I hI b hb).2.2

namespace FullDressedLoopForm

variable {t : CoreTerm C G k} {d : κ → ℕ} (F : FullDressedLoopForm t γ (d := d))
  (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds) (W : TermGroup C γ t.label.ord_le)

/-- **The domain `𝒟_W` of the production of a group, as a set of pairs** ([WL]
`eq:production-space`): the pairs of `productionSpace`, without their outer variables. -/
def productionDomain : Set (PairOn N (W.2.dependenceSet (8 * C.M))) :=
  Prod.fst '' F.productionSpace c bs W

variable {F c bs W} in
/-- `𝒟_W` is the union of the sets `𝒮_j(U)|_{X^+_W}` about the real configurations `U` of the step
`j = j(W)` ([WL] `eq:production-space`). -/
theorem mem_productionDomain {q : PairOn N (W.2.dependenceSet (8 * C.M))} :
    q ∈ F.productionDomain c bs W ↔
      ∃ p ∈ F.realConf (W.1 + 1), q ∈ W.productionNbhd c bs p.1 :=
  ⟨fun ⟨p, ⟨U, hU, hq⟩, hp⟩ ↦ ⟨(U, p.2), hU, hp ▸ hq⟩,
    fun ⟨p, hp, hq⟩ ↦ ⟨(q, p.2), ⟨p.1, hp, hq⟩, rfl⟩⟩

/-- **The reference data belong to the domain of the production** ([WL] `cor:production-bound`, for
`𝒟_W` in the place of the space of the step): if the trivial configuration is a real configuration
of the step `j = j(W)` and `𝖺_j > 0`, the trivial pair lies in `𝒟_W`. -/
theorem trivial_mem_productionDomain (ha : 0 < (bs (W.1 + 1)).stepRadius)
    (h1 : ((1 : GField G C.size), 0) ∈ F.realConf (W.1 + 1)) :
    PairOn.trivial ∈ F.productionDomain c bs W :=
  mem_productionDomain.2 ⟨_, h1, by
    rw [TermGroup.productionNbhd, GField.toConfig_one]
    exact trivial_mem_stepNbhd ha c.cF_pos⟩

end FullDressedLoopForm

/-! ### The flat subtraction -/

/-- **The flat subtraction on the domain of the production** ([WL] `sec:small-field-map`, "The flat
parts"; `cor:production-bound`, on `𝒟_W` in the place of the space of the step and with the exponent
`a r n(W)` of the transport in the place of `ν σ(W)`).  Let `W` be a group with one interval of the
term, on closed loops, made at the step `j`, and `𝒟_W` the union of the sets `𝒮_j(U)|_{X^+_W}` about
the real configurations `U` of the step `j` of a form `F` (`eq:production-space`).  Let `Y` be a
function of the pairs, holomorphic on each of the sets `𝒮_j(U)|_{X^+_W}` and covariant on `𝒟_W`,
with `‖Y‖ ≤ B` there.  Then there are functions `T i` which agree with the extension of the
representation `π i` on the Zariski closure of `G`, the tensor `V` of the transports along the
interval, the ordered products of `T i` at the oriented links of the pair, and a number `s`,
`|s| ≤ B`, such that `Y - s V`

* vanishes at the trivial pair;
* is holomorphic on `𝒮_j(U)|_{X^+_W}` for every real configuration `U` of the step;
* satisfies the covariance law `eq:covariance-law` on `𝒟_W`;
* has `sup_{𝒟_W} ‖Y - s V‖ + |s| ≤ 3 e^{a r n(W)} B`.

Assumed here: the holomorphy and the covariance of `Y` (expected from `lem:new-insertions`), its
bound (expected from `eq:group-sup`), that the trivial configuration is a real configuration of the
step (expected from `def:dressed-loop`(iii)), and `0 < 𝖺_j ≤ r`, `2 c_π ≤ a`.  The form `F` is not
assumed dressed: only its real configurations enter. -/
theorem exists_flatSubtraction_on_productionSpace [CompactSpace G.carrier]
    {t : CoreTerm C G k} (π : κ → Irrep G)
    (F : FullDressedLoopForm t γ (d := fun i ↦ (π i).dim))
    (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (W : TermGroup C γ t.label.ord_le)
    (Y : PairOn N (W.2.dependenceSet (8 * C.M)) →
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ)
    (a r B : ℝ) (ha : 0 ≤ a) (hbs : 0 < (bs (W.1 + 1)).stepRadius)
    (hbr : (bs (W.1 + 1)).stepRadius ≤ r) (hπ : ∀ i, 2 * (π i).toUnitaryRep.repConst ≤ a)
    (hγ : ∀ i, ∃ x, IsPathFromTo x (γ i) x) (hW : W.2.intervals.card = 1)
    (h1 : ((1 : GField G C.size), 0) ∈ F.realConf (W.1 + 1))
    (hYh : ∀ p ∈ F.realConf (W.1 + 1), PairOn.HolomorphicOn G (W.productionNbhd c bs p.1) Y)
    (hYc : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toUnitaryRep.toGL) W.2.intervals
      (F.productionDomain c bs W) Y)
    (hYB : ∀ q ∈ F.productionDomain c bs W, ‖Y q‖ ≤ B) :
    ∃ (T : ∀ i, (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin (π i).dim) (Fin (π i).dim) ℂ)
      (V : PairOn N (W.2.dependenceSet (8 * C.M)) →
        ⨂[ℂ] I : W.2.intervals, Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ) (s : ℂ),
      (∀ i (g : zariskiClosure G.carrier), T i g = (π i).toUnitaryRep.extension g) ∧
      (∀ q, V q = ⨂ₜ[ℂ] I : W.2.intervals,
        ((CyclicArc.elems (γ I.1.1) I.1.2).map (fun b ↦ T I.1.1 (q.toConfig.val b))).prod) ∧
      (Y - s • V) PairOn.trivial = 0 ∧
      (∀ p ∈ F.realConf (W.1 + 1),
        PairOn.HolomorphicOn G (W.productionNbhd c bs p.1) (Y - s • V)) ∧
      IsCovariantInsertion ℂ γ (fun i ↦ (π i).toUnitaryRep.toGL) W.2.intervals
        (F.productionDomain c bs W) (Y - s • V) ∧
      ‖s‖ ≤ B ∧ (⨆ q ∈ F.productionDomain c bs W, ‖(Y - s • V) q‖ₑ) + ‖s‖ₑ ≤
        ENNReal.ofReal (3 * Real.exp (a * r * #(W.2.traversals C.M)) * B) := by
  have hr : 0 ≤ r := hbs.le.trans hbr
  have hj : (W.1 : ℕ) + 1 ≤ C.k := W.1.isLt.trans_le t.label.ord_le
  have hmove : ∀ q ∈ F.productionDomain c bs W, ∃ (U : GField G C.size)
      (Bs : List (Form1 N C.size)), ∀ b ∈ bondsIn (W.2.dependenceSet (8 * C.M)),
        (∀ A ∈ Bs, A b.1 b.2 ∈ G.lieC) ∧
        (Bs.map (fun A ↦ ‖A b.1 b.2‖)).sum ≤ r / C.L ^ ((W.1 : ℕ) + 1) ∧
        q.toConfig b.1 b.2 = (Bs.map (fun A ↦ expU (Complex.I • A b.1 b.2))).prod *
          U.toConfig b.1 b.2 := fun q hq ↦
    let ⟨p, _, hq⟩ := FullDressedLoopForm.mem_productionDomain.1 hq
    ⟨p.1, W.exists_moves_of_mem_productionNbhd hq hbr⟩
  -- the subtraction on `𝒟_W`, its holomorphy left aside
  obtain ⟨T, V, s, hT, hV, h0, -, hc, hs, hsup⟩ :=
    W.2.exists_flatSubtraction_transport_of_subset hj π (8 * C.M) _ Y (Set.empty_subset _) a r B
      ha hr hπ hγ hW (F.trivial_mem_productionDomain c bs W hbs h1)
      ((hYh _ h1).mono (Set.empty_subset _)) hYc hYB hmove
  obtain rfl : V = _ := funext hV
  exact ⟨T, _, s, hT, hV, h0, fun p hp ↦ (hYh p hp).sub_smul
    (UnitaryRep.holomorphicOn_tprod_transport_of_extension (fun i ↦ (π i).toUnitaryRep)
      W.2.intervals _ T hT fun _ hq ↦
        (W.norm_tprod_transport_le_of_mem_productionNbhd hT ha hr hbr hπ hq).1) s, hc, hs, hsup⟩

end CoreLean.WilsonLoop

module

public import CoreLean.WilsonLoop.Proof.GroupTransportPlaces
public import CoreLean.WilsonLoop.Proof.HolomorphicTransportTensor
public import CoreLean.WilsonLoop.Proof.InsertionTransport
public import CoreLean.WilsonLoop.Proof.SingletonFlatInsertion
public import CoreLean.WilsonLoop.Proof.TransportDescent
import CoreLean.WilsonLoop.Core.MovedPairForms

/-!
# The flat subtraction with the transport of the pair — [WL] `sec:small-field-map`

The insertion `Y_W` of a group with one interval `I_W` is split as
`Y_W = c_W π(𝐔(I_W)) + Y^d_W`, where `c_W` is its flat value and `π(𝐔(I_W))` the transport of the
configuration along the interval ([WL] `sec:small-field-map`, "The flat parts").  This file takes
for the transport one function of the pair, the tensor of the ordered products of the extension
of `π` to the Zariski closure of `G` at the oriented links, and proves for this function what the
subtraction asks: the covariance law, the value at the trivial pair, holomorphy and the bound.

## Main statements

* `PairOn.val_toConfig_mem`, `PairOn.MemComplexified.val_mem_zariskiClosure`: the oriented links
  of a complex pair lie in the Zariski closure of `G`.
* `UnitaryRep.prod_map_eq_apply_prod_of_extension`, `UnitaryRep.prod_map_val_eq_apply_hol`: the
  ordered product of the extension at the links is the extension at their ordered product, the
  `π(𝐔(γ))` of [WL].
* `UnitaryRep.prod_map_val_smul`, `UnitaryRep.isCovariantInsertion_tprod_transport_of_extension`:
  the covariance law of the transport of a pair and of the tensor of the transports.
* `IsCovariantInsertion.exists_flatSubtraction_of_norm_le`: the flat subtraction with its bound, for
  any subtracted insertion with the identity as flat value.
* `InsertionGroup.intervalMovesLE_and_eq_of_bondsIn` restricts a presentation by small moves
  on the dependence set to the intervals of the group.
* `InsertionGroup.norm_tprod_transport_le_of_extension_of_intervalMovesLE`: the transport bound
  for a configuration presented by small moves on the bonds of the intervals.
* `InsertionGroup.exists_flatSubtraction_transport_of_extension`,
  `InsertionGroup.exists_flatSubtraction_transport_of_subset`,
  `InsertionGroup.exists_flatSubtraction_transport`: the flat subtraction on a group with one
  interval.

## Implementation notes

* The covariance law is proved from the links alone: if the links of two pairs are in the Zariski
  closure of `G`, no choice of presentations `𝐔 = e^{iB¹}⋯e^{iBᵐ}U` enters.  The presentations are
  used for the bound only, and to see that the links are in the closure.
* The domain `D` is any set of pairs which contains the trivial pair and whose points are small
  moves of gauge fields.  The sets of [WL] `eq:production-space` are of this kind
  (`exists_transportMove_of_mem_stepNbhd`).
* The covariance and the bounds are on `D`, the holomorphy in the pair is on a subset `D₀`.  In [WL]
  the supremum of `cor:production-bound` is over the space of the step, while the holomorphy in the
  pair is on the sets of `eq:production-space` which it contains (`def:dressed-loop`(iii)).

## References

[WL] `eq:production-space`, `eq:covariance-law`, `eq:group-product`, `eq:group-sup`,
`lem:new-insertions`, `sec:small-field-map`, `cor:production-bound`.
-/

@[expose] public section

open Finset Matrix.GeneralLinearGroup PiTensorProduct CoreLean.LatticePaths
open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The oriented links of a complex pair -/

namespace PairOn

variable {N n : ℕ} [NeZero n] {X : Finset (Site n)} {q : PairOn N X}

/-- **The oriented links of a pair lie in a subgroup** which contains its first entries: the
configuration is continued by `1` off the bonds of `X`. -/
theorem val_toConfig_mem {S : Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : ∀ b, q.U b ∈ S)
    (b : Bond n) : q.toConfig.val b ∈ S := by
  unfold Config.val
  split_ifs
  exacts [toConfig_mem h _ _, S.inv_mem (toConfig_mem h _ _)]

/-- **The oriented links of a complex pair lie in the Zariski closure of `G`**, which contains
`G^c` ([WL] `eq:production-space`). -/
theorem MemComplexified.val_mem_zariskiClosure {G : GaugeGroup N} [CompactSpace G.carrier]
    (hq : q.MemComplexified G) (b : Bond n) : q.toConfig.val b ∈ zariskiClosure G.carrier :=
  val_toConfig_mem (fun b ↦ G.complexified_le_zariskiClosure (hq b).1) b

end PairOn

/-! ### The transport as a function of the configuration -/

namespace UnitaryRep

variable {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

section

variable {d : ℕ} {π : UnitaryRep G d}
  {T : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin d) (Fin d) ℂ}

/-- A function which agrees with the extension of `π` on the Zariski closure of `G` is
multiplicative there. -/
theorem apply_mul_of_extension (hT : ∀ g : zariskiClosure G.carrier, T g = π.extension g)
    {g h : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hg : g ∈ zariskiClosure G.carrier)
    (hh : h ∈ zariskiClosure G.carrier) : T (g * h) = T g * T h := by
  have := hT (⟨g, hg⟩ * ⟨h, hh⟩)
  rwa [map_mul, ← hT, ← hT] at this

/-- A function which agrees with the extension of `π` on the Zariski closure of `G` is `π` on
`G`. -/
theorem apply_coe_of_extension (hT : ∀ g : zariskiClosure G.carrier, T g = π.extension g)
    (g : G.carrier) : T g = π g :=
  (hT ⟨g, le_zariskiClosure _ g.2⟩).trans (π.extension_of_mem g)

/-- **The ordered product of the extension of `π` along a list is the extension at the ordered
product**, for elements of the Zariski closure of `G`; the product lies in the closure. -/
theorem prod_map_eq_apply_prod_of_extension
    (hT : ∀ g : zariskiClosure G.carrier, T g = π.extension g) {ι : Type*}
    {f : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} {l : List ι}
    (hl : ∀ b ∈ l, f b ∈ zariskiClosure G.carrier) :
    (l.map f).prod ∈ zariskiClosure G.carrier ∧
      (l.map fun b ↦ T (f b)).prod = T (l.map f).prod := by
  induction l with
  | nil => exact ⟨by simp, by simpa using (apply_coe_of_extension hT 1).symm⟩
  | cons b l ih =>
    obtain ⟨hmem, hprod⟩ := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
    have hb := hl b List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, hprod]
    exact ⟨mul_mem hb hmem, (apply_mul_of_extension hT hb hmem).symm⟩

/-- **The transport `π(𝐔(γ))` along a path** ([WL] `eq:covariance-law`, `lem:new-insertions`): the
ordered product of the extension of `π` at the oriented links of `𝐔` is the extension at the
parallel transport `𝐔(γ)`, if the links lie in the Zariski closure of `G`. -/
theorem prod_map_val_eq_apply_hol (hT : ∀ g : zariskiClosure G.carrier, T g = π.extension g)
    {V : Config N n} {p : List (Bond n)} (hp : ∀ b ∈ p, V.val b ∈ zariskiClosure G.carrier) :
    (p.map fun b ↦ T (V.val b)).prod = T (V.hol p) :=
  (prod_map_eq_apply_prod_of_extension hT hp).2

/-- **Covariance of the transport of a pair** ([WL] `eq:covariance-law`): along a path from `x` to
`y` on the bonds of `X`, the transport of `q^v` is `π(v(x)) π(𝐔(γ)) π(v(y))⁻¹`, for a gauge
transformation `v` with values in `G` and a pair `q` whose links along the path are in the Zariski
closure of `G`. -/
theorem prod_map_val_smul [NeZero n] {X : Finset (Site n)}
    (hT : ∀ g : zariskiClosure G.carrier, T g = π.extension g) (v : GaugeTransform G.carrier n)
    {q : PairOn N X} {x y : Site n} {p : List (Bond n)} (hp : IsPathFromTo x p y)
    (hpX : ∀ b ∈ p, b.posCoord ∈ bondsIn X)
    (hq : ∀ b ∈ p, q.toConfig.val b ∈ zariskiClosure G.carrier) :
    (p.map fun b ↦ T ((GaugeTransform.map G.carrier.subtype v • q).toConfig.val b)).prod =
      (π.toGL (v x) : Matrix (Fin d) (Fin d) ℂ) * (p.map fun b ↦ T (q.toConfig.val b)).prod *
        (↑(π.toGL (v y))⁻¹ : Matrix (Fin d) (Fin d) ℂ) := by
  have hmem (z : Site n) : (v z : (Matrix (Fin N) (Fin N) ℂ)ˣ) ∈ zariskiClosure G.carrier :=
    le_zariskiClosure _ (v z).2
  have hval : ∀ b ∈ p, (GaugeTransform.map G.carrier.subtype v • q).toConfig.val b =
      v b.site * q.toConfig.val b * (v b.plus : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ := fun b hb ↦ by
    obtain ⟨hs, hs'⟩ := Bond.posCoord_mem_bondsIn.1 (hpX b hb)
    exact (Config.val_congr (q.eqOnBondsIn_toConfig_gauge _) hs hs').trans (Config.val_gauge _ _ b)
  have hlink : ∀ b ∈ p, T ((GaugeTransform.map G.carrier.subtype v • q).toConfig.val b) =
      (π.toGL (v b.site) : Matrix (Fin d) (Fin d) ℂ) * T (q.toConfig.val b) *
        (↑(π.toGL (v b.plus))⁻¹ : Matrix (Fin d) (Fin d) ℂ) := fun b hb ↦ by
    rw [hval b hb, apply_mul_of_extension hT (mul_mem (hmem _) (hq b hb)) (inv_mem (hmem _)),
      apply_mul_of_extension hT (hmem _) (hq b hb), ← map_inv]
    exact congrArg₂ (· * _ * ·) (apply_coe_of_extension hT _)
      (apply_coe_of_extension hT (v b.plus)⁻¹)
  rw [List.map_congr_left hlink]
  exact hp.prod_map_units_mul_mul_inv (fun z ↦ π.toGL (v z)) _

end

section Tensor

variable [NeZero n] {κ : Type*} {γ : κ → List (Bond n)} {d : κ → ℕ} {π : ∀ i, UnitaryRep G (d i)}
  {S : Finset (Σ i, CyclicArc (γ i).length)} {X : Finset (Site n)}
  {T : ∀ i, (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin (d i)) (Fin (d i)) ℂ}

/-- **The tensor of the transports of a pair along arcs of closed loops is a covariant insertion**
([WL] `eq:covariance-law`; `lem:new-insertions`, "Covariance", for the transports), on every set
`D` of pairs on `X` whose links along the arcs lie in the Zariski closure of `G`, as those of the
pairs of `eq:production-space` do.  The bonds of the arcs are bonds of `X`. -/
theorem isCovariantInsertion_tprod_transport_of_extension
    (hT : ∀ i (g : zariskiClosure G.carrier), T i g = (π i).extension g) {D : Set (PairOn N X)}
    (hγ : ∀ i, ∃ x, IsPathFromTo x (γ i) x)
    (hX : ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2, b.posCoord ∈ bondsIn X)
    (hD : ∀ q ∈ D, ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      q.toConfig.val b ∈ zariskiClosure G.carrier) :
    IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) S D fun q ↦ ⨂ₜ[ℂ] I : S,
      ((CyclicArc.elems (γ I.1.1) I.1.2).map fun b ↦ T I.1.1 (q.toConfig.val b)).prod := by
  intro v q hq _
  rw [unitsConjL_tprod]
  refine congrArg (PiTensorProduct.tprod ℂ) (funext fun I ↦ ?_)
  obtain ⟨x, hx⟩ := hγ I.1.1
  exact prod_map_val_smul (hT I.1.1) v (CyclicArc.isPathFromTo_elems hx) (hX I.1 I.2)
    (hD q hq I.1 I.2)

/-- **The transports at the trivial pair are the identity** ([WL] `sec:small-field-map`, "The flat
parts"). -/
theorem tprod_transport_trivial
    (hT : ∀ i (g : zariskiClosure G.carrier), T i g = (π i).extension g) :
    (⨂ₜ[ℂ] I : S, ((CyclicArc.elems (γ I.1.1) I.1.2).map fun b ↦
      T I.1.1 ((PairOn.trivial : PairOn N X).toConfig.val b)).prod) =
      ⨂ₜ[ℂ] I : S, (1 : Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) := by
  have h (i : κ) : T i 1 = 1 := by simpa using apply_coe_of_extension (hT i) 1
  simp [h, Config.val]

end Tensor

end UnitaryRep

/-! ### The flat subtraction on a group with one interval -/

/-- **The flat subtraction with its bound** ([WL] `sec:small-field-map`, "The flat parts";
`cor:production-bound`): let `Y` and `V` be covariant insertions with one interval on a set `D` of
pairs which contains the trivial pair, with `V(1, 0) = ⨂ₜ 1`, `‖Y‖ ≤ P` and `‖V‖ ≤ e^z` on `D`,
and holomorphic on a set `D₀`. There is a number `c`, `|c| ≤ P`, such that `Y - c V` vanishes at
the trivial pair, is covariant on `D` with `sup_D ‖Y - c V‖ + |c| ≤ 3 e^z P`, and is holomorphic
on `D₀`. No relation between `D₀` and `D` is used: in [WL] the supremum is over the space of the
step, and the holomorphy in the pair is on the sets of `eq:production-space`. This puts together
`IsCovariantInsertion.exists_flatSubtraction` and `iSup_enorm_sub_smul_add_enorm_le`. -/
theorem IsCovariantInsertion.exists_flatSubtraction_of_norm_le {N n : ℕ} [NeZero n]
    {G : GaugeGroup N} {κ : Type*} {γ : κ → List (Bond n)} {π : κ → Irrep G}
    {S : Finset (Σ c, CyclicArc (γ c).length)} {X : Finset (Site n)} {D D₀ : Set (PairOn N X)}
    {Y V : PairOn N X → ⨂[ℂ] I : S, Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ}
    {P z : ℝ} (hS : S.card = 1) (hD : PairOn.trivial ∈ D)
    (hY : IsCovariantInsertion ℂ γ (fun c ↦ (π c).toUnitaryRep.toGL) S D Y)
    (hV : IsCovariantInsertion ℂ γ (fun c ↦ (π c).toUnitaryRep.toGL) S D V)
    (hYh : PairOn.HolomorphicOn G D₀ Y) (hVh : PairOn.HolomorphicOn G D₀ V)
    (hV₀ : V PairOn.trivial =
      ⨂ₜ[ℂ] I : S, (1 : Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ))
    (hz : 0 ≤ z) (hYP : ∀ q ∈ D, ‖Y q‖ ≤ P) (hVz : ∀ q ∈ D, ‖V q‖ ≤ Real.exp z) :
    ∃ c : ℂ, (Y - c • V) PairOn.trivial = 0 ∧ PairOn.HolomorphicOn G D₀ (Y - c • V) ∧
      IsCovariantInsertion ℂ γ (fun c ↦ (π c).toUnitaryRep.toGL) S D (Y - c • V) ∧
      ‖c‖ ≤ P ∧ (⨆ q ∈ D, ‖Y q - c • V q‖ₑ) + ‖c‖ₑ ≤ ENNReal.ofReal (3 * Real.exp z * P) := by
  obtain ⟨c, h0, hcov, q, hq, hc⟩ := hY.exists_flatSubtraction hS hD hV hV₀
  exact ⟨c, h0, hYh.sub_smul hVh c, hcov, hc.trans (hYP q hq),
    iSup_enorm_sub_smul_add_enorm_le hz hYP hVz (.inr ⟨q, hq, hc⟩)⟩

namespace InsertionGroup

/-- A presentation of `V` by small moves on the bonds of the dependence set ([WL]
`eq:space-of-step`, `eq:production-space`) gives the move bound and the reconstruction on
every interval, as used in `eq:group-product` and `cor:production-bound`. Both orientations
use the positive bond `b.posCoord`. -/
theorem intervalMovesLE_and_eq_of_bondsIn
    {n N : ℕ} [NeZero n] {g : CubeGrid n} {κ : Type*} [DecidableEq κ]
    {γ : κ → List (Bond n)} (W : InsertionGroup g γ) {G : GaugeGroup N}
    {ρ : ℕ} {δ : ℝ} {Bs : List (Form1 N n)} {U : GField G n} {V : Config N n}
    (h : ∀ b ∈ bondsIn (W.dependenceSet ρ),
      (∀ B ∈ Bs, B b.1 b.2 ∈ G.lieC) ∧
      (Bs.map (fun B ↦ ‖B b.1 b.2‖)).sum ≤ δ ∧
      V b.1 b.2 = (Bs.map (fun B ↦ expU (Complex.I • B b.1 b.2))).prod *
        U.toConfig b.1 b.2) :
    W.IntervalMovesLE G Bs δ ∧
      ∀ I ∈ W.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
        V b.posCoord.1 b.posCoord.2 =
          (Bs.map fun B ↦ expU (Complex.I • B b.posCoord.1 b.posCoord.2)).prod *
            U.toConfig b.posCoord.1 b.posCoord.2 := by
  have hmove := fun I (hI : I ∈ W.intervals) b (hb : b ∈ CyclicArc.elems (γ I.1) I.2) ↦
    h _ (W.posCoord_mem_bondsIn_of_mem_elems (W.places_subset_of_mem hI) ρ hb)
  refine ⟨?_, fun I hI b hb ↦ (hmove I hI b hb).2.2⟩
  intro I hI b hb
  obtain ⟨hLie, hsum, -⟩ := hmove I hI b hb
  exact ⟨hLie, hsum⟩

variable {C : CubeSystem} {N k : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}

/-- **The transport factor read from the oriented links of `V`** ([WL] `eq:group-product`,
`cor:production-bound`). On the bonds of the intervals we assume both a presentation
`V = e^{iB¹}⋯e^{iBᵐ}U` and the move bound `r L^{-(k+1)}` (expected from `def:dressed-loop`(iii)).
The oriented links there belong to the Zariski closure of `G`, and the tensor of the transports
has projective norm at most `e^{a r n(W)}` for `2 c_π ≤ a`. -/
theorem norm_tprod_transport_le_of_extension_of_intervalMovesLE
    (hk : k + 1 ≤ C.k) {d : κ → ℕ}
    {π : ∀ i, UnitaryRep G (d i)} (W : InsertionGroup (C.pi (k + 1) hk) γ)
    {T : ∀ i, (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hT : ∀ i (g : zariskiClosure G.carrier), T i g = (π i).extension g) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a) {V : Config N C.size}
    (U : GField G C.size) (Bs : List (Form1 N C.size))
    (hm : W.IntervalMovesLE G Bs (r / C.L ^ (k + 1)))
    (hV : ∀ I ∈ W.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      V b.posCoord.1 b.posCoord.2 =
        (Bs.map fun B ↦ expU (Complex.I • B b.posCoord.1 b.posCoord.2)).prod *
          U.toConfig b.posCoord.1 b.posCoord.2) :
    (∀ I ∈ W.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      V.val b ∈ zariskiClosure G.carrier) ∧
    ‖⨂ₜ[ℂ] I : W.intervals,
        ((CyclicArc.elems (γ I.1.1) I.1.2).map fun b ↦ T I.1.1 (V.val b)).prod‖ ≤
      Real.exp (a * r * #(W.traversals C.M)) := by
  have hG := G.lieInput_of_compactSpace
  refine ⟨fun I hI b hb ↦ (UnitaryRep.bondTransportC_eq_of_extension hG (hT I.1) U Bs V b
    (hm I hI b hb).1 (hV I hI b hb)).1, ?_⟩
  have htransport (I : W.intervals) :
      ((CyclicArc.elems (γ I.1.1) I.1.2).map fun b ↦ T I.1.1 (V.val b)).prod =
        (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2) :=
    (UnitaryRep.transportC_eq_prod_of_extension hG (hT I.1.1) U Bs V _
      (fun b hb ↦ (hm I.1 I.2 b hb).1) (hV I.1 I.2)).symm
  simpa only [htransport] using
    W.norm_tprod_transportC_intervals_le_of_intervalMovesLE hk π hG U Bs ha hr hπ hm

/-- The interval transport bound of [WL] `eq:group-product`, `cor:production-bound` with the
move bound and the presentation of `V` given together at each bond. -/
theorem norm_tprod_transport_le_of_extension (hk : k + 1 ≤ C.k) {d : κ → ℕ}
    {π : ∀ i, UnitaryRep G (d i)} (W : InsertionGroup (C.pi (k + 1) hk) γ)
    {T : ∀ i, (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hT : ∀ i (g : zariskiClosure G.carrier), T i g = (π i).extension g) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a) {V : Config N C.size}
    (U : GField G C.size) (Bs : List (Form1 N C.size))
    (hV : ∀ I ∈ W.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      (∀ B ∈ Bs, B b.posCoord.1 b.posCoord.2 ∈ G.lieC) ∧
      (Bs.map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ r / C.L ^ (k + 1) ∧
      V b.posCoord.1 b.posCoord.2 =
        (Bs.map fun B ↦ expU (Complex.I • B b.posCoord.1 b.posCoord.2)).prod *
          U.toConfig b.posCoord.1 b.posCoord.2) :
    (∀ I ∈ W.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      V.val b ∈ zariskiClosure G.carrier) ∧
    ‖⨂ₜ[ℂ] I : W.intervals,
        ((CyclicArc.elems (γ I.1.1) I.1.2).map fun b ↦ T I.1.1 (V.val b)).prod‖ ≤
      Real.exp (a * r * #(W.traversals C.M)) :=
  W.norm_tprod_transport_le_of_extension_of_intervalMovesLE hk hT ha hr hπ U Bs
    (fun I hI b hb ↦ ⟨(hV I hI b hb).1, (hV I hI b hb).2.1⟩)
    fun I hI b hb ↦ (hV I hI b hb).2.2

variable (hk : k + 1 ≤ C.k) (W : InsertionGroup (C.pi (k + 1) hk) γ) (π : κ → Irrep G) (ρ : ℕ)
  (D : Set (PairOn N (W.dependenceSet ρ)))
  (Y : PairOn N (W.dependenceSet ρ) →
    ⨂[ℂ] I : W.intervals, Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ)

/-- **The flat subtraction with the transport of the pair** ([WL] `sec:small-field-map`, "The flat
parts", `Y_W = c_W π(𝐔(I_W)) + Y^d_W`; `cor:production-bound`, `S_W ≤ 3 e^{ν σ(W)} P(W)` with the
exponent `a r n(W)` of the transport in the place of `ν σ(W)`), for a group with one interval on
closed loops and any functions `T i` which agree with the extensions of the irreducible
representations on the Zariski closure of `G`.

The insertion `Y` is assumed covariant and bounded by `P` on a set `D` of pairs, and holomorphic
on a subset `D₀` of it (expected from `lem:new-insertions` and `eq:group-sup`). The set `D`
contains the trivial pair, and each of its points is on the bonds of `X_W` a move
`e^{iB¹}⋯e^{iBᵐ}U` of a gauge field with `Σ_j ‖Bʲ‖ ≤ r L^{-(k+1)}`. Then there is a number `c`,
`|c| ≤ P`, such that `Y - c V`, where `V` is the tensor of the transports, vanishes at the trivial
pair, is covariant on `D` with `sup_D ‖Y - c V‖ + |c| ≤ 3 e^{a r n(W)} P`, and is holomorphic on
`D₀`. -/
theorem exists_flatSubtraction_transport_of_extension {D₀ : Set (PairOn N (W.dependenceSet ρ))}
    (hD₀ : D₀ ⊆ D)
    {T : ∀ i, (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin (π i).dim) (Fin (π i).dim) ℂ}
    (hT : ∀ i (g : zariskiClosure G.carrier), T i g = (π i).toUnitaryRep.extension g)
    {V : PairOn N (W.dependenceSet ρ) →
      ⨂[ℂ] I : W.intervals, Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ}
    (hV : ∀ q, V q = ⨂ₜ[ℂ] I : W.intervals,
      ((CyclicArc.elems (γ I.1.1) I.1.2).map (fun b ↦ T I.1.1 (q.toConfig.val b))).prod)
    {a r P : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).toUnitaryRep.repConst ≤ a)
    (hγ : ∀ i, ∃ x, IsPathFromTo x (γ i) x) (hW : W.intervals.card = 1)
    (hD : PairOn.trivial ∈ D) (hYh : PairOn.HolomorphicOn G D₀ Y)
    (hYc : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toUnitaryRep.toGL) W.intervals D Y)
    (hYP : ∀ q ∈ D, ‖Y q‖ ≤ P)
    (hmove : ∀ q ∈ D, ∃ (U : GField G C.size) (Bs : List (Form1 N C.size)),
      ∀ b ∈ bondsIn (W.dependenceSet ρ),
        (∀ B ∈ Bs, B b.1 b.2 ∈ G.lieC) ∧
        (Bs.map (fun B ↦ ‖B b.1 b.2‖)).sum ≤ r / C.L ^ (k + 1) ∧
        q.toConfig b.1 b.2 = (Bs.map (fun B ↦ expU (Complex.I • B b.1 b.2))).prod *
          U.toConfig b.1 b.2) :
    ∃ c : ℂ, (Y - c • V) PairOn.trivial = 0 ∧ PairOn.HolomorphicOn G D₀ (Y - c • V) ∧
      IsCovariantInsertion ℂ γ (fun i ↦ (π i).toUnitaryRep.toGL) W.intervals D (Y - c • V) ∧
      ‖c‖ ≤ P ∧ (⨆ q ∈ D, ‖Y q - c • V q‖ₑ) + ‖c‖ₑ ≤
        ENNReal.ofReal (3 * Real.exp (a * r * #(W.traversals C.M)) * P) := by
  obtain rfl : V = _ := funext hV
  have hX : ∀ I ∈ W.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      b.posCoord ∈ bondsIn (W.dependenceSet ρ) := fun I hI b hb ↦
    W.posCoord_mem_bondsIn_of_mem_elems (W.places_subset_of_mem hI) ρ hb
  have hbound := fun q hq ↦
    let ⟨U, Bs, hU⟩ := hmove q hq
    let ⟨hm, heq⟩ := W.intervalMovesLE_and_eq_of_bondsIn (V := q.toConfig) hU
    W.norm_tprod_transport_le_of_extension_of_intervalMovesLE hk hT ha hr hπ U Bs hm heq
  have hclosure := fun q hq ↦ (hbound q hq).1
  exact hYc.exists_flatSubtraction_of_norm_le hW hD
    (UnitaryRep.isCovariantInsertion_tprod_transport_of_extension hT hγ hX hclosure) hYh
    (UnitaryRep.holomorphicOn_tprod_transport_of_extension
      (fun i ↦ (π i).toUnitaryRep) W.intervals D₀ T hT fun q hq ↦ hclosure q (hD₀ hq))
    (UnitaryRep.tprod_transport_trivial hT) (mul_nonneg (mul_nonneg ha hr) (Nat.cast_nonneg _))
    hYP fun q hq ↦ (hbound q hq).2

/-- **The flat subtraction with the transport of the pair**, existence of the transport included:
`InsertionGroup.exists_flatSubtraction_transport_of_extension` for the extensions of the
representations continued by `0` off the Zariski closure of `G` (`UnitaryRep.extensionOrZero`).
One tensor `V`, a function of the links of the pair, has all the properties: the covariance and the
bounds are on `D`, the holomorphy is on the subset `D₀`. -/
theorem exists_flatSubtraction_transport_of_subset {D₀ : Set (PairOn N (W.dependenceSet ρ))}
    (hD₀ : D₀ ⊆ D) (a r P : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hπ : ∀ i, 2 * (π i).toUnitaryRep.repConst ≤ a)
    (hγ : ∀ i, ∃ x, IsPathFromTo x (γ i) x) (hW : W.intervals.card = 1)
    (hD : PairOn.trivial ∈ D) (hYh : PairOn.HolomorphicOn G D₀ Y)
    (hYc : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toUnitaryRep.toGL) W.intervals D Y)
    (hYP : ∀ q ∈ D, ‖Y q‖ ≤ P)
    (hmove : ∀ q ∈ D, ∃ (U : GField G C.size) (Bs : List (Form1 N C.size)),
      ∀ b ∈ bondsIn (W.dependenceSet ρ),
        (∀ B ∈ Bs, B b.1 b.2 ∈ G.lieC) ∧
        (Bs.map (fun B ↦ ‖B b.1 b.2‖)).sum ≤ r / C.L ^ (k + 1) ∧
        q.toConfig b.1 b.2 = (Bs.map (fun B ↦ expU (Complex.I • B b.1 b.2))).prod *
          U.toConfig b.1 b.2) :
    ∃ (T : ∀ i, (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin (π i).dim) (Fin (π i).dim) ℂ)
      (V : PairOn N (W.dependenceSet ρ) →
        ⨂[ℂ] I : W.intervals, Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ) (c : ℂ),
      (∀ i (g : zariskiClosure G.carrier), T i g = (π i).toUnitaryRep.extension g) ∧
      (∀ q, V q = ⨂ₜ[ℂ] I : W.intervals,
        ((CyclicArc.elems (γ I.1.1) I.1.2).map (fun b ↦ T I.1.1 (q.toConfig.val b))).prod) ∧
      (Y - c • V) PairOn.trivial = 0 ∧ PairOn.HolomorphicOn G D₀ (Y - c • V) ∧
      IsCovariantInsertion ℂ γ (fun i ↦ (π i).toUnitaryRep.toGL) W.intervals D (Y - c • V) ∧
      ‖c‖ ≤ P ∧ (⨆ q ∈ D, ‖Y q - c • V q‖ₑ) + ‖c‖ₑ ≤
        ENNReal.ofReal (3 * Real.exp (a * r * #(W.traversals C.M)) * P) :=
  ⟨fun i ↦ (π i).toUnitaryRep.extensionOrZero, _, _, fun i ↦ (π i).toUnitaryRep.extensionOrZero_coe,
    fun _ ↦ rfl, (W.exists_flatSubtraction_transport_of_extension hk π ρ D Y hD₀
      (fun i ↦ (π i).toUnitaryRep.extensionOrZero_coe) (fun _ ↦ rfl) ha hr hπ hγ hW hD hYh hYc hYP
      hmove).choose_spec⟩

/-- **The flat subtraction with the transport of the pair, on one set `D`**: the case `D₀ = D` of
`InsertionGroup.exists_flatSubtraction_transport_of_subset`, where the holomorphy, the covariance
and the bounds are all on `D`. -/
theorem exists_flatSubtraction_transport (a r P : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hπ : ∀ i, 2 * (π i).toUnitaryRep.repConst ≤ a)
    (hγ : ∀ i, ∃ x, IsPathFromTo x (γ i) x) (hW : W.intervals.card = 1)
    (hD : PairOn.trivial ∈ D) (hYh : PairOn.HolomorphicOn G D Y)
    (hYc : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toUnitaryRep.toGL) W.intervals D Y)
    (hYP : ∀ q ∈ D, ‖Y q‖ ≤ P)
    (hmove : ∀ q ∈ D, ∃ (U : GField G C.size) (Bs : List (Form1 N C.size)),
      ∀ b ∈ bondsIn (W.dependenceSet ρ),
        (∀ B ∈ Bs, B b.1 b.2 ∈ G.lieC) ∧
        (Bs.map (fun B ↦ ‖B b.1 b.2‖)).sum ≤ r / C.L ^ (k + 1) ∧
        q.toConfig b.1 b.2 = (Bs.map (fun B ↦ expU (Complex.I • B b.1 b.2))).prod *
          U.toConfig b.1 b.2) :
    ∃ (T : ∀ i, (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin (π i).dim) (Fin (π i).dim) ℂ)
      (V : PairOn N (W.dependenceSet ρ) →
        ⨂[ℂ] I : W.intervals, Matrix (Fin (π I.1.1).dim) (Fin (π I.1.1).dim) ℂ) (c : ℂ),
      (∀ i (g : zariskiClosure G.carrier), T i g = (π i).toUnitaryRep.extension g) ∧
      (∀ q, V q = ⨂ₜ[ℂ] I : W.intervals,
        ((CyclicArc.elems (γ I.1.1) I.1.2).map (fun b ↦ T I.1.1 (q.toConfig.val b))).prod) ∧
      (Y - c • V) PairOn.trivial = 0 ∧ PairOn.HolomorphicOn G D (Y - c • V) ∧
      IsCovariantInsertion ℂ γ (fun i ↦ (π i).toUnitaryRep.toGL) W.intervals D (Y - c • V) ∧
      ‖c‖ ≤ P ∧ (⨆ q ∈ D, ‖Y q - c • V q‖ₑ) + ‖c‖ₑ ≤
        ENNReal.ofReal (3 * Real.exp (a * r * #(W.traversals C.M)) * P) :=
  W.exists_flatSubtraction_transport_of_subset hk π ρ D Y subset_rfl a r P ha hr hπ hγ hW hD hYh hYc
    hYP hmove

end InsertionGroup

end CoreLean.WilsonLoop

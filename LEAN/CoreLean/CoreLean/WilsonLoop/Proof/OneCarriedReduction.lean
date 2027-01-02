module

public import CoreLean.WilsonLoop.Core.CovariantInsertion
public import CoreLean.WilsonLoop.Proof.InductiveStepData
public import CoreLean.WilsonLoop.Proof.ReductionGaugePath
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.Subsingleton
import CoreLean.WilsonLoop.Proof.CovariantInsertionDisc
import CoreLean.WilsonLoop.Proof.GaugeInsertionDeviation

/-!
# The gauge reduction of one carried insertion — [WL] `prop:one-carried`(ii)

Let `q = (𝐔, 𝐉)` be a point of `𝒮_{j+m}(V)` and `Y` the insertion, with one interval, of a group
made at the step `j`.  In a gauge in which `V` is slowly varying on a box about the group, the path
of `IsStepNbhdRep.carriedStepBounds_reductionGauge` ends at a pair `q' = (𝐔^{u_1}, R(u_1) 𝐉)` with
the bounds of `eq:reduced-datum`, and `‖Y(q)‖ ≤ 2 ‖Y(q')‖`.

## Main definitions

* `TermGroup.IsCovariantInsertion` records holomorphy and covariance near the gauge orbit.
* `TermGroup.HasReducedPair` requires one endpoint for all such insertions.
  `FullDressedLoopForm.HasReducedPair` only asks for the insertion of the given form.

## Main statements

* `CarriedStepBounds.smul` transports the bounds under a change of gauge.
* `PairOn.HolomorphicOn.norm_le_of_path`: `eq:carried-identity` for the norms.
* `IsStepNbhdRep.exists_reducedPair_forall_of_isSlowGauge` gives one reduced pair for every
  holomorphic covariant insertion on the step neighbourhood.
* `TermGroup.hasReducedPair_of_isSlowGauge` returns that pair to the original gauge of
  the background for any group with one interval.
* `TermGroup.IsCovariantInsertion.sub` lets the same estimate apply to a difference of
  insertions in [WL] `prop:torus-consistency`(iii).

## Implementation notes

* The holomorphy is given on the set `𝒮_j(V)` of one configuration `V`, which is not gauge
  invariant.  `lem:complexified-covariance` needs only the small gauge transformations
  (`PairOn.IsLocallyGaugeInvariant`).
* The factor `π(u_1(x'_W))` is estimated directly, in place of `π(𝐔(I_W))` and the base point form.

## References

* [WL] `prop:one-carried`, `eq:reduced-datum`, `eq:carried-identity`, `lem:gauge-reduction`,
  `lem:background-gauge`, `lem:complexified-covariance`, `lem:space-inclusion`.
-/

@[expose] public section

open Finset Filter Complex CoreLean.LatticePaths
open scoped Topology Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Covariant insertions on production neighbourhoods -/

section Endpoints

variable {N k : ℕ} {G : GaugeGroup N} {Λ : ℝ} {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  {C : CubeSystem} {t : CoreTerm C G k} {γ : κ → List (Bond C.size)} {hk : k ≤ C.k}

/-- Holomorphy and the gauge law of [WL] `eq:production-space` and `eq:covariance-law` near
the real gauge orbit of `V`. On a single neighbourhood, `CoreLean.WilsonLoop.IsCovariantInsertion`
asks for the law when both points lie there. Here it holds even when the transform leaves
that neighbourhood, as the full production domain `𝒟_W` in [WL] is gauge invariant. -/
protected structure TermGroup.IsCovariantInsertion (π : ∀ i, UnitaryRep G (d i))
    (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds) (W : TermGroup C γ hk)
    (V : GField G C.size)
    (f : PairOn N (W.2.dependenceSet (8 * C.M)) →
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) : Prop where
  /-- Holomorphy near every real gauge transform of the background. -/
  holomorphicOn : ∀ w : GaugeTransform G.carrier C.size,
    PairOn.HolomorphicOn G (W.productionNbhd c bs (w • V)) f
  /-- The gauge law for every point based at such a transform. -/
  covariant : ∀ w v : GaugeTransform G.carrier C.size, ∀ p ∈ W.productionNbhd c bs (w • V),
    f (GaugeTransform.map G.carrier.subtype v • p) =
      insertionConj ℂ γ (v.repUnits fun i ↦ (π i).toGL) W.2.intervals (f p)

namespace TermGroup.IsCovariantInsertion

variable {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
  {W : TermGroup C γ hk} {V : GField G C.size}
  {f f' : PairOn N (W.2.dependenceSet (8 * C.M)) →
    ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}

/-- Restrict [WL] `eq:covariance-law` to pairs in one production neighbourhood whose
transforms also belong to it. -/
theorem isCovariantInsertion (h : W.IsCovariantInsertion π c bs V f)
    (w : GaugeTransform G.carrier C.size) :
    IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) W.2.intervals (W.productionNbhd c bs (w • V)) f :=
  fun v p hp _ ↦ h.covariant w v p hp

/-- The zero insertion satisfies [WL] `eq:covariance-law` on every production neighbourhood. -/
theorem zero : W.IsCovariantInsertion π c bs V 0 where
  holomorphicOn _ := holomorphicOnSet_const 0
  covariant _ _ _ _ := (map_zero _).symm

/-- Scalar multiples preserve holomorphy and [WL] `eq:covariance-law`. -/
theorem smul (h : W.IsCovariantInsertion π c bs V f) (z : ℂ) :
    W.IsCovariantInsertion π c bs V (z • f) where
  holomorphicOn w := (holomorphicOnSet_const z).smul (h.holomorphicOn w)
  covariant w v p hp := by
    simp only [Pi.smul_apply, h.covariant w v p hp, map_smul]

/-- Changing the base along its gauge orbit preserves the neighbourhoods on which
[WL] `eq:production-space` and `eq:covariance-law` are required. -/
theorem smul_base (h : W.IsCovariantInsertion π c bs V f) (w : GaugeTransform G.carrier C.size) :
    W.IsCovariantInsertion π c bs (w • V) f where
  holomorphicOn v := by rw [smul_smul]; exact h.holomorphicOn _
  covariant v := by rw [smul_smul]; exact h.covariant _

/-- The difference of the two insertions in [WL] `prop:torus-consistency`(iii) obeys the
same gauge law on the common production neighbourhoods. -/
theorem sub (h : W.IsCovariantInsertion π c bs V f) (h' : W.IsCovariantInsertion π c bs V f') :
    W.IsCovariantInsertion π c bs V (f - f') where
  holomorphicOn w := (h.holomorphicOn w).sub (h'.holomorphicOn w)
  covariant w v p hp := by
    simp only [Pi.sub_apply, h.covariant w v p hp, h'.covariant w v p hp, map_sub]

end TermGroup.IsCovariantInsertion

/-- The endpoint in [WL] `prop:one-carried`(ii), `eq:reduced-datum`, shared by all covariant
insertions as in `prop:torus-consistency`(iii). In particular the same pair works for two
insertions and their difference. -/
def TermGroup.HasReducedPair (π : ∀ i, UnitaryRep G (d i)) (c : DressedLoopConstants Λ)
    (bs : ℕ → DressedLoopBounds) (W : TermGroup C γ hk) (V : GField G C.size)
    (q : PairOn N (W.2.dependenceSet (8 * C.M))) (r s δ : ℝ) : Prop :=
  ∃ q' A, CarriedStepBounds G C.toScales c.βd c.cF (W.1 + 1)
    (5 * r * δ * (bs (W.1 + 1)).stepRadius) (2 * s * (bs (W.1 + 1)).stepRadius) V.toConfig q' A ∧
    ∀ f, W.IsCovariantInsertion π c bs V f → ‖f q‖ ≤ 2 * ‖f q'‖

namespace FullDressedLoopForm

/-- The endpoint needed from [WL] `eq:reduced-datum` and `lem:complexified-covariance`.
For a single interval, covariance at the endpoint fixing its start costs just the norm of
the representation at the other end. The resulting factor two allows Schwarz on `Y_W`
itself, without passing to its base point form. -/
def HasReducedPair (F : FullDressedLoopForm t γ (d := d)) (c : DressedLoopConstants Λ)
    (bs : ℕ → DressedLoopBounds) (W : TermGroup C γ t.label.ord_le) (V : GField G C.size)
    (q : PairOn N (W.2.dependenceSet (8 * C.M))) (r s δ : ℝ) : Prop :=
  ∃ q' A, CarriedStepBounds G C.toScales c.βd c.cF (W.1 + 1)
    (5 * r * δ * (bs (W.1 + 1)).stepRadius) (2 * s * (bs (W.1 + 1)).stepRadius)
    V.toConfig q' A ∧ ‖F.insertion W q 0‖ₑ ≤ 2 * ‖F.insertion W q' 0‖ₑ

end FullDressedLoopForm

variable [Fintype κ] {F : FullDressedLoopForm t γ (d := d)}
  {W : TermGroup C γ t.label.ord_le} {V : GField G C.size} {c : DressedLoopConstants Λ}
  {bs : ℕ → DressedLoopBounds} {π : ∀ i, UnitaryRep G (d i)} {u : ℂ} {hG : G.LieInput}

/-- At zero outer variables the insertion of a fully dressed group satisfies the two
conditions for gauge reduction by [WL] `def:dressed-loop`(iii) and `eq:production-space`. -/
theorem FullDressedLoopForm.IsFullyDressed.isCovariantInsertion
    (h : F.IsFullyDressed π c bs u hG) (hW : W ∈ F.groups) (hV : (V, 0) ∈ F.realConf (W.1 + 1)) :
    W.IsCovariantInsertion π c bs V fun p ↦ F.insertion W p 0 := by
  have hr (w : GaugeTransform G.carrier C.size) : (w • V, 0) ∈ F.realConf (W.1 + 1) := by
    have := h.smul_mem_realConf (W.1 + 1) W.1.2 _ hV w
    rwa [Scales.adLatticeForms_zero] at this
  refine ⟨fun w ↦ h.holomorphicOn_insertion W hW _ (hr w), fun w v p hp ↦ ?_⟩
  have := h.insertion_gauge W hW v p 0
    (h.productionSpace_subset_domain W hW (p, 0) ⟨w • V, hr w, hp⟩)
  rwa [Scales.adLatticeForms_zero] at this

/-- Specializing the common endpoint of [WL] `prop:torus-consistency`(iii) to the insertion
of the form gives the estimate used in `prop:one-carried`(ii). -/
theorem TermGroup.HasReducedPair.hasReducedPair {q r s δ}
    (hq : W.HasReducedPair π c bs V q r s δ)
    (h : F.IsFullyDressed π c bs u hG) (hW : W ∈ F.groups) (hV : (V, 0) ∈ F.realConf (W.1 + 1)) :
    F.HasReducedPair c bs W V q r s δ := by
  obtain ⟨q', A, hb, hf⟩ := hq
  refine ⟨q', A, hb, ?_⟩
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (hf _ (h.isCovariantInsertion hW hV))

end Endpoints

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The change of gauge -/

namespace CarriedStepBounds

variable {S : Scales} {βd cF a₁ a₂ : ℝ} {j : ℕ} {U : Config N S.size}
  {X : Finset (Site S.size)} {q : PairOn N X} {A' : Form1 N S.size}

/-- **The bounds are gauge covariant** ([WL] `sec:carried-complex`), as the conditions of
`IsStepNbhdRep.smul`. -/
theorem smul [NeZero N] (h : CarriedStepBounds G S βd cF j a₁ a₂ U q A')
    (v : GaugeTransform G.carrier S.size) :
    CarriedStepBounds G S βd cF j a₁ a₂ (GaugeTransform.map G.carrier.subtype v • U)
      (GaugeTransform.map G.carrier.subtype v • q) (AdF1 (fun x ↦ (v x : GLN)) A') where
  rep := h.rep.smul v
  grad_lt x μ ν hp := by
    have e := congrFun (Dfw_gauge (S.spacing 0 : ℂ) U (fun x ↦ (v x : GLN)) μ (A' ν)) x
    refine lt_of_eq_of_lt (congrArg (S.spacing j ^ 2 * ‖·‖) e) ?_
    rw [AdF0, G.opNorm_Ad (v x).2]
    exact h.grad_lt x μ ν hp
  plaq_lt x μ ν hμν hp :=
    (hs_plaq_toConfig_gauge_sub_one (q := q) (p := (x, μ, ν)) (fun x ↦ v x) hp).trans_lt
      (h.plaq_lt x μ ν hμν hp)
  size := let ⟨γ, hγ, hγa, hJ⟩ := h.size; ⟨γ, hγ, hγa, hJ.gauge fun x _ ↦ (v x).2⟩

end CarriedStepBounds

/-! ### The insertion along the path -/

section Insertion

variable {n : ℕ} [NeZero n] [CompactSpace G.carrier] {X : Finset (Site n)} {D : Set (PairOn N X)}
  {κ : Type*} {γ : κ → List (Bond n)} {d : κ → ℕ} {π : ∀ i, UnitaryRep G (d i)}
  {T : Finset (Σ i, CyclicArc (γ i).length)}
  {Y : PairOn N X → ⨂[ℂ] I : T, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}

/-- **The complexified covariance of an insertion with one interval** ([WL]
`lem:complexified-covariance`, `eq:carried-identity`): for a path `u_t` of complex gauge
transformations which starts at `1`, stays in the set `D` and ends with `u_1(x_I) = 1` at the start
`x_I` of the interval, `Y(q) = Y(q^{u_1}) π(u_1(x'_I))` with the end `x'_I`; hence
`‖Y(q)‖ ≤ ‖π(u_1(x'_I))‖ ‖Y(q^{u_1})‖`.  The factor at `x'_I` is estimated directly, without the
base point form `eq:base-point-form`. -/
theorem PairOn.HolomorphicOn.norm_le_of_path [Subsingleton T] (I : T) (hY : HolomorphicOn G D Y)
    (hDc : ∀ p ∈ D, p.MemComplexified G) (hD : IsLocallyGaugeInvariant G D)
    (hcov : ∀ v : GaugeTransform G.carrier n, ∀ q ∈ D,
      Y (GaugeTransform.map G.carrier.subtype v • q) =
        insertionConj ℂ γ (v.repUnits fun i ↦ (π i).toGL) T (Y q))
    (hx : I.1.2.startSite (γ I.1.1) ∈ X) (hx' : I.1.2.endSite (γ I.1.1) ∈ X) {q : PairOn N X}
    {u : ℝ → Site n → GLN} (hu : ∀ t x, u t x ∈ G.complexified)
    (huc : ∀ x, Continuous fun t ↦ (u t x : Mat)) (hu0 : ∀ x, u 0 x = 1)
    (huD : ∀ t ∈ Set.Icc (0 : ℝ) 1, q.gauge (u t) ∈ D) (hux : u 1 (I.1.2.startSite (γ I.1.1)) = 1) :
    ‖Y q‖ ≤ ‖(π I.1.1).complexified ⟨u 1 (I.1.2.endSite (γ I.1.1)), hu 1 _⟩‖ *
      ‖Y (q.gauge (u 1))‖ := by
  -- the matrix of the insertion, in the one factor of the tensor product
  let e := PiTensorProduct.subsingletonEquiv (R := ℂ)
    (s := fun I : T ↦ Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) I
  have he (x) : ‖e x‖ = ‖x‖ := PiTensorProduct.norm_subsingletonEquiv I x
  have hF : HolomorphicOn G D fun p ↦ e (Y p) := HolomorphicOnSet.comp_differentiable hY
    (e.toLinearMap.mkContinuous 1 fun x ↦ ((he x).trans (one_mul _).symm).le).differentiable
  have hFc : IsGaugeCovariant (π I.1.1) (I.1.2.startSite (γ I.1.1)) (I.1.2.endSite (γ I.1.1)) D
      fun p ↦ e (Y p) := fun v p hp ↦ by
    refine (congrArg e (hcov v p hp)).trans ((PiTensorProduct.subsingletonEquiv_unitsConjL I _ _
      (Y p)).trans ?_)
    exact congrArg (fun w : (Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)ˣ ↦
      (π I.1.1 (v (I.1.2.startSite (γ I.1.1))) : Matrix _ _ ℂ) * e (Y p) * (w : Matrix _ _ ℂ))
      (map_inv (π I.1.1).toGL _).symm
  have h := hF.covariant_of_path hDc hD hFc hx hx' (fun t _ x _ ↦ hu t x)
    (fun x _ ↦ (huc x).continuousOn) (fun x _ ↦ hu0 x) huD
  rw [show (⟨u 1 (I.1.2.startSite (γ I.1.1)), hu 1 _⟩ : G.complexified) = 1 from Subtype.ext hux,
    map_one, one_mul] at h
  have h' : e (Y q) = e (Y (q.gauge (u 1))) *
      (π I.1.1).complexified ⟨u 1 (I.1.2.endSite (γ I.1.1)), hu 1 _⟩ := by
    rw [h, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  rw [← he, h', mul_comm, ← he (Y (q.gauge (u 1)))]
  exact norm_mul_le _ _

end Insertion

section ReducedPair

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {S : Scales}
  {βd cF ρ c τ b δ a r s : ℝ} {j m : ℕ}
  {U : Config N S.size} {X Y : Finset (Site S.size)} {q : PairOn N Y} {A' ζ : Form1 N S.size}
  {B : LatticeBox S.size} {κ : Type*} {γ : κ → List (Bond S.size)} {d : κ → ℕ}
  {π : ∀ i, UnitaryRep G (d i)} {T : Finset (Σ i, CyclicArc (γ i).length)}
  {F : PairOn N X → ⨂[ℂ] I : T, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}

/-- **One endpoint in a slow gauge** ([WL] `lem:gauge-reduction`, `prop:one-carried`(ii),
`eq:reduced-datum`). Let `q` lie in `𝒮_{j+m}(U)` on `Y` with radius `τ`. The real background
`U` varies slowly on a box in `Y` of side at most `(9/8) δ L^{j+m}`. The box contains `X` with
its bonds, both ends of the single interval `I` in `X`, and the bonds from its start `x_I`
to `x_I + e_μ`.

For the step-`j` radius `a`, take `r, s` with `τ L^{-m} ≤ r a` and `τ L^{-2m} ≤ s a`.
The gauge path ends at a pair `q'` with radius `5rδa` for the field and `2sa` for the
differences, curvature and current. Every holomorphic covariant insertion on `𝒮_j(U)|_X`
with the given representation satisfies `‖F(q|_X)‖ ≤ 2 ‖F(q')‖` at this same pair.
The representation constant enters only through `8 c_π τ ≤ 1`. -/
theorem IsStepNbhdRep.exists_reducedPair_forall_of_isSlowGauge [Subsingleton T] (I : T)
    (h : IsStepNbhdRep G S βd cF (j + m) τ U q A') (hc : ReductionConstants G ρ c)
    (hUG : LatticeKappa.IsGField G U) (hn : j + m ≤ S.k) (hβ₀ : 0 ≤ βd) (hβ₁ : βd ≤ 1)
    (hcF : 0 ≤ cF) (hXY : X ⊆ Y) (hBY : ∀ x ∈ B.sites, x ∈ Y) (hXB : ∀ x ∈ X, x ∈ B.sites)
    (hXb : ∀ e ∈ bondsIn X, B.IsBond ⟨e.2, e.1, true⟩)
    (hx₀ : ∀ μ, B.IsBond ⟨I.1.2.startSite (γ I.1.1), μ, true⟩)
    (hx : I.1.2.startSite (γ I.1.1) ∈ X) (hx' : I.1.2.endSite (γ I.1.1) ∈ X)
    (hU : B.IsSlowGauge G U ζ (b * (S.spacing 0 / S.spacing (j + m)))
      (b * (S.spacing 0 / S.spacing (j + m)) ^ 2))
    (hτ : τ ≤ reductionThreshold ρ c) (hb₀ : 0 ≤ b) (hb : b ≤ reductionThreshold ρ c)
    (hδ : δ ≤ 1 / 2) (hD : B.side * (S.spacing 0 / S.spacing (j + m)) ≤ 9 / 8 * δ)
    (hπ : 8 * (π I.1.1).repConst * τ ≤ 1) (ha₀ : 0 ≤ a) (ha : a ≤ ρ / 2)
    (hr₀ : 0 ≤ r) (hr : τ * ((S.L : ℝ) ^ m)⁻¹ ≤ r * a) (hs : τ * ((S.L : ℝ) ^ m)⁻¹ ^ 2 ≤ s * a)
    (hr₁ : 3 * r ≤ 1) (hsr : 2 * s ≤ 5 * r * δ) :
    ∃ q' A, CarriedStepBounds G S βd cF j (5 * r * δ * a) (2 * s * a) U q' A ∧
      ∀ F : PairOn N X → ⨂[ℂ] I : T, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ,
        PairOn.HolomorphicOn G (stepNbhd G S βd cF j a U X) F →
        (∀ v : GaugeTransform G.carrier S.size, ∀ p ∈ stepNbhd G S βd cF j a U X,
          F (GaugeTransform.map G.carrier.subtype v • p) =
            insertionConj ℂ γ (v.repUnits fun i ↦ (π i).toGL) T (F p)) →
        ‖F (q.restrict hXY)‖ ≤ 2 * ‖F q'‖ := by
  have hG := G.lieInput_of_compactSpace
  have hLm : 0 < ((S.L : ℝ) ^ m)⁻¹ := inv_pos.2 (pow_pos (Nat.cast_pos.2 S.L_pos) _)
  obtain ⟨hpath, hone⟩ := h.carriedStepBounds_reductionGauge hG hc hUG hn hβ₀ hβ₁ hcF hXY hBY hXB
    hXb hx₀ hU hτ hb₀ hb hδ hD
  have hsv := h.isSlowlyVarying hG hBY hU hx₀
  have hδ₀ : 0 ≤ δ := by
    have : 0 ≤ B.side * (S.spacing 0 / S.spacing (j + m)) :=
      mul_nonneg (Nat.cast_nonneg _) (div_pos (S.spacing_pos _) (S.spacing_pos _)).le
    linarith only [this, hD]
  have h₂ : 2 * τ * ((S.L : ℝ) ^ m)⁻¹ ^ 2 ≤ 2 * s * a := by linarith only [hs]
  have h₃ : 2 * s * a ≤ 5 * r * δ * a := mul_le_mul_of_nonneg_right hsr ha₀
  set u := B.reductionGauge (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) (I.1.2.startSite (γ I.1.1))
  -- the path stays in the set of the step `j`
  have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (q.restrict hXY).gauge (u t) ∈ stepNbhd G S βd cF j a U X := by
    have h₄ : 2 * s * a ≤ 3 * r * a := mul_le_mul_of_nonneg_right
      (by linarith only [hsr, mul_le_mul_of_nonneg_left hδ hr₀, hr₀]) ha₀
    refine stepNbhd_mono (by linarith only [mul_le_mul_of_nonneg_right hr₁ ha₀] : 3 * r * a ≤ a) hcF
      (((hpath t ht).of_scale_add (f := 3 * τ) (fun e he ↦ (hpath t ht).rep.form_lt e he) hβ₀ hcF
        ?_ h₂ h₄).mem_stepNbhd)
    linarith only [hr]
  refine ⟨(q.restrict hXY).gauge (u 1), _, (hpath 1 (Set.right_mem_Icc.2 zero_le_one)).of_scale_add
    hone hβ₀ hcF ?_ h₂ h₃, fun F hF hcov ↦ ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 5 * δ)]
  refine (hF.norm_le_of_path I (fun p ⟨_, hp⟩ ↦ hp.memComplexified hG fun e _ ↦
      G.carrier_le_complexified (hUG _ _)) (isLocallyGaugeInvariant_stepNbhd hc hG hUG
        ((Nat.le_add_right j m).trans hn) hβ₀ hβ₁ ha) hcov hx hx'
    (hsv.reductionGauge_mem_complexified hG) LatticeBox.continuous_reductionGauge
    LatticeBox.reductionGauge_zero hmem (LatticeBox.reductionGauge_base 1)).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  -- the factor at the end of the interval
  have hω := hsv.norm_reductionField_le (hXB _ hx')
  have hωC := hsv.reductionField_mem hG (I.1.2.endSite (γ I.1.1))
  have hu₁ : u 1 (I.1.2.endSite (γ I.1.1)) = expU (Complex.I • B.reductionField
      (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) (I.1.2.startSite (γ I.1.1))
        (I.1.2.endSite (γ I.1.1))) :=
    congrArg (fun Z : Mat ↦ expU (Complex.I • Z)) (one_smul ℝ _)
  have hcπ := (π I.1.1).repConst_nonneg
  have hτ₀ : 0 < τ := let ⟨_, hγ, hγτ, _⟩ := h.size; hγ.trans_lt hγτ
  have hω' : ‖B.reductionField (fun μ x ↦ (S.spacing 0 : ℂ) • A' μ x) (I.1.2.startSite (γ I.1.1))
      (I.1.2.endSite (γ I.1.1))‖ ≤ 9 / 4 * τ := by
    refine hω.trans ?_
    have := mul_le_mul_of_nonneg_left (hD.trans (mul_le_mul_of_nonneg_left hδ (by norm_num)))
      hτ₀.le
    linarith only [this]
  refine (congrArg (‖(π I.1.1).complexified ·‖) (Subtype.ext hu₁ : (⟨_, _⟩ : G.complexified) =
    ⟨_, GaugeGroup.expU_I_smul_mem_complexified hωC⟩)).trans_le ?_
  rw [(π I.1.1).complexified_expU hG hωC]
  refine ((π I.1.1).norm_complexExp_le hG hωC).trans ?_
  rw [← Real.le_log_iff_exp_le two_pos]
  have := mul_le_mul_of_nonneg_left hω' (mul_nonneg zero_le_two hcπ)
  linarith only [this, hπ, Real.log_two_gt_d9]

/-- The single-insertion estimate of [WL] `prop:one-carried`(ii), `eq:carried-identity`,
in a slowly varying gauge. See `IsStepNbhdRep.exists_reducedPair_forall_of_isSlowGauge` for
one endpoint shared by all such insertions. -/
theorem IsStepNbhdRep.exists_reducedPair_of_isSlowGauge [Subsingleton T] (I : T)
    (h : IsStepNbhdRep G S βd cF (j + m) τ U q A') (hc : ReductionConstants G ρ c)
    (hUG : LatticeKappa.IsGField G U) (hn : j + m ≤ S.k) (hβ₀ : 0 ≤ βd) (hβ₁ : βd ≤ 1)
    (hcF : 0 ≤ cF) (hXY : X ⊆ Y) (hBY : ∀ x ∈ B.sites, x ∈ Y) (hXB : ∀ x ∈ X, x ∈ B.sites)
    (hXb : ∀ e ∈ bondsIn X, B.IsBond ⟨e.2, e.1, true⟩)
    (hx₀ : ∀ μ, B.IsBond ⟨I.1.2.startSite (γ I.1.1), μ, true⟩)
    (hx : I.1.2.startSite (γ I.1.1) ∈ X) (hx' : I.1.2.endSite (γ I.1.1) ∈ X)
    (hU : B.IsSlowGauge G U ζ (b * (S.spacing 0 / S.spacing (j + m)))
      (b * (S.spacing 0 / S.spacing (j + m)) ^ 2))
    (hτ : τ ≤ reductionThreshold ρ c) (hb₀ : 0 ≤ b) (hb : b ≤ reductionThreshold ρ c)
    (hδ : δ ≤ 1 / 2) (hD : B.side * (S.spacing 0 / S.spacing (j + m)) ≤ 9 / 8 * δ)
    (hπ : 8 * (π I.1.1).repConst * τ ≤ 1) (ha₀ : 0 ≤ a) (ha : a ≤ ρ / 2)
    (hr₀ : 0 ≤ r) (hr : τ * ((S.L : ℝ) ^ m)⁻¹ ≤ r * a) (hs : τ * ((S.L : ℝ) ^ m)⁻¹ ^ 2 ≤ s * a)
    (hr₁ : 3 * r ≤ 1) (hsr : 2 * s ≤ 5 * r * δ)
    (hF : PairOn.HolomorphicOn G (stepNbhd G S βd cF j a U X) F)
    (hcov : ∀ v : GaugeTransform G.carrier S.size, ∀ p ∈ stepNbhd G S βd cF j a U X,
      F (GaugeTransform.map G.carrier.subtype v • p) =
        insertionConj ℂ γ (v.repUnits fun i ↦ (π i).toGL) T (F p)) :
    ∃ q' A, CarriedStepBounds G S βd cF j (5 * r * δ * a) (2 * s * a) U q' A ∧
      ‖F (q.restrict hXY)‖ ≤ 2 * ‖F q'‖ := by
  obtain ⟨q', A, hb, hle⟩ := h.exists_reducedPair_forall_of_isSlowGauge (π := π) I hc hUG hn
    hβ₀ hβ₁ hcF hXY hBY hXB hXb hx₀ hx hx' hU hτ hb₀ hb hδ hD hπ ha₀ ha hr₀ hr hs hr₁ hsr
  exact ⟨q', A, hb, hle F hF hcov⟩

end ReducedPair

section Group

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem} {k m : ℕ}
  {Λ ρ cg τ b δ r s : ℝ} {hk : k ≤ C.k} {κ : Type*} [DecidableEq κ]
  {γ : κ → List (Bond C.size)} {d : κ → ℕ} {W : TermGroup C γ hk}
  {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
  {π : ∀ i, UnitaryRep G (d i)} {V : GField G C.size}

local notation "XW" => InsertionGroup.dependenceSet (TaggedGroup.toInsertionGroup (Sigma.snd W))
  (8 * C.M)
local notation "aW" => DressedLoopBounds.stepRadius (bs (Fin.val (Sigma.fst W) + 1))

/-- **One reduced pair for a group with a single interval** ([WL] `prop:one-carried`(ii),
`eq:reduced-datum`, `prop:torus-consistency`(iii)). Let `j` be the production step of `W`
with radius `a`, and `q` a point of `𝒮_{j+m}(V)` of radius `τ` on the fine lattice. Suppose
`v • V` varies slowly on a box of side at most `(9/8) δ L^{j+m}` containing `X_W^+` with
its bonds and the bonds from the interval start `x_W` to `x_W + e_μ`.

With `τ L^{-m} ≤ r a` and `τ L^{-2m} ≤ s a`, the endpoint returned to the gauge of `V`
has field radius `5rδa` and radius `2sa` for the differences, curvature and current.
It gives the factor-two estimate for every covariant insertion near the orbit of `V`. -/
theorem TermGroup.hasReducedPair_of_isSlowGauge (hW : ¬ W.2.IsCross)
    (hγ : ∀ i, ∃ x, IsPathFromTo x (γ i) x)
    {q : PairOn N (univ : Finset (Site C.size))}
    (hq : q ∈ stepNbhd G C.toScales c.βd c.cF (W.1 + 1 + m) τ V.toConfig univ)
    (hc : ReductionConstants G ρ cg) (hn : W.1 + 1 + m ≤ C.k) {v : GaugeTransform G.carrier C.size}
    {B : LatticeBox C.size} {ζ : Form1 N C.size} (hXB : ∀ x ∈ XW, x ∈ B.sites)
    (hXb : ∀ e ∈ bondsIn XW, B.IsBond ⟨e.2, e.1, true⟩)
    (hx₀ : ∀ I ∈ W.2.intervals, ∀ μ, B.IsBond ⟨I.2.startSite (γ I.1), μ, true⟩)
    (hU : B.IsSlowGauge G (v • V).toConfig ζ
      (b * (C.toScales.spacing 0 / C.toScales.spacing (W.1 + 1 + m)))
      (b * (C.toScales.spacing 0 / C.toScales.spacing (W.1 + 1 + m)) ^ 2))
    (hτ : τ ≤ reductionThreshold ρ cg) (hb₀ : 0 ≤ b) (hb : b ≤ reductionThreshold ρ cg)
    (hδ : δ ≤ 1 / 2)
    (hD : B.side * (C.toScales.spacing 0 / C.toScales.spacing (W.1 + 1 + m)) ≤ 9 / 8 * δ)
    (hπ : ∀ i, 8 * (π i).repConst * τ ≤ 1) (ha₀ : 0 ≤ aW) (ha : aW ≤ ρ / 2)
    (hr₀ : 0 ≤ r) (hr : τ * ((C.L : ℝ) ^ m)⁻¹ ≤ r * aW)
    (hs : τ * ((C.L : ℝ) ^ m)⁻¹ ^ 2 ≤ s * aW) (hr₁ : 3 * r ≤ 1) (hsr : 2 * s ≤ 5 * r * δ) :
    W.HasReducedPair π c bs V (q.restrict (subset_univ XW)) r s δ := by
  obtain ⟨A', hq⟩ := hq
  obtain ⟨I, hI⟩ := W.2.toInsertionGroup.exists_intervals_eq_singleton hW
  have hIW : I ∈ W.2.intervals := hI ▸ mem_singleton_self I
  have : Subsingleton W.2.intervals := by rw [hI]; infer_instance
  have hlen := W.2.len_pos I hIW
  have hplace {i : ℕ} (hi : i < I.2.len) := W.2.ends_subset_dependenceSet
    (W.2.places_subset_of_mem hIW (CyclicArc.mem_places_mk.2 (I.2.pos_mem_positions hi))) (8 * C.M)
  have hx : I.2.startSite (γ I.1) ∈ XW := by
    have := hplace hlen (mem_insert_self _ _)
    rwa [CyclicArc.pos_zero] at this
  have hx' : I.2.endSite (γ I.1) ∈ XW := by
    obtain ⟨x, hx⟩ := hγ I.1
    rw [CyclicArc.endSite_eq_plus hx hlen]
    exact hplace (by omega) (mem_insert_of_mem (mem_singleton_self _))
  -- Reduce in the slow gauge before choosing an insertion.
  have hVv : (v • V).toConfig = GaugeTransform.map G.carrier.subtype v • V.toConfig :=
    GField.toConfig_smul v V
  have hq₁ : IsStepNbhdRep G C.toScales c.βd c.cF (W.1 + 1 + m) τ (v • V).toConfig
    (GaugeTransform.map G.carrier.subtype v • q) _ := hVv ▸ hq.smul v
  obtain ⟨Q, A, hQ, hle⟩ := hq₁.exists_reducedPair_forall_of_isSlowGauge
    (π := π) (X := XW) ⟨I, hIW⟩ hc
    (GField.isGField_toConfig _) hn c.βd_pos.le c.βd_lt_one.le c.cF_pos.le (subset_univ _)
    (fun _ _ ↦ mem_univ _) hXB hXb (hx₀ I hIW) hx hx' hU hτ hb₀ hb hδ hD (hπ I.1) ha₀ ha hr₀ hr hs
    hr₁ hsr
  -- the radii are at most that of the step
  have hrδ : 5 * r * δ ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hδ hr₀, hr₁]
  have hra : r * aW ≤ aW := mul_le_of_le_one_left ha₀ (by linarith only [hr₀, hr₁])
  have hsa : s * aW ≤ aW := mul_le_of_le_one_left ha₀ (by linarith only [hrδ, hsr])
  have hmem : Q ∈ W.productionNbhd c bs (v • V) :=
    stepNbhd_mono (mul_le_of_le_one_left ha₀ hrδ) c.cF_pos.le hQ.mem_stepNbhd
  have hqX : q.restrict (subset_univ XW) ∈ W.productionNbhd c bs V :=
    have h₀ := hq.restrict (subset_univ XW)
    (h₀.toCarriedStepBounds.of_scale_add h₀.form_lt c.βd_pos.le c.cF_pos.le
      (hr.trans hra) (hs.trans hsa) le_rfl).mem_stepNbhd
  -- back to the gauge of `V`
  have hQ' := hQ.smul v⁻¹
  rw [hVv, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hQ'
  refine ⟨_, _, hQ', fun f hf ↦ ?_⟩
  have hle' : ‖f (GaugeTransform.map G.carrier.subtype v • q.restrict (subset_univ XW))‖ ≤
      2 * ‖f Q‖ := hle f (hf.holomorphicOn v) (hf.covariant v)
  have hcov := hf.covariant 1 v
  rw [one_smul] at hcov
  rw [hcov _ hqX, norm_insertionConj_repUnits_apply] at hle'
  rw [hf.covariant v v⁻¹ Q hmem, norm_insertionConj_repUnits_apply]
  exact hle'

end Group

section Dressed

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {C : CubeSystem} {k m : ℕ}
  {Λ ρ cg τ b δ r s : ℝ} {t : CoreTerm C G k} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {γ : κ → List (Bond C.size)} {d : κ → ℕ} {F : FullDressedLoopForm t γ (d := d)}
  {W : TermGroup C γ t.label.ord_le} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
  {π : ∀ i, UnitaryRep G (d i)} {u : ℂ} {hG : G.LieInput} {V : GField G C.size}

local notation "XW" => InsertionGroup.dependenceSet (TaggedGroup.toInsertionGroup (Sigma.snd W))
  (8 * C.M)
local notation "aW" => DressedLoopBounds.stepRadius (bs (Fin.val (Sigma.fst W) + 1))

/-- The reduced pair estimate of [WL] `prop:one-carried`(ii), `eq:reduced-datum`, for the
insertion of the deviation group itself at zero outer variables. The uniform estimate
`TermGroup.hasReducedPair_of_isSlowGauge` applies to any group with one interval. -/
theorem FullDressedLoopForm.IsFullyDressed.exists_reducedPair_of_isSlowGauge
    (h : F.IsFullyDressed π c bs u hG) (hW : F.IsDeviationSpecies W)
    (hγ : ∀ i, ∃ x, IsPathFromTo x (γ i) x) (hV : (V, 0) ∈ F.realConf (W.1 + 1))
    {q : PairOn N (univ : Finset (Site C.size))}
    (hq : q ∈ stepNbhd G C.toScales c.βd c.cF (W.1 + 1 + m) τ V.toConfig univ)
    (hc : ReductionConstants G ρ cg) (hn : W.1 + 1 + m ≤ C.k) {v : GaugeTransform G.carrier C.size}
    {B : LatticeBox C.size} {ζ : Form1 N C.size} (hXB : ∀ x ∈ XW, x ∈ B.sites)
    (hXb : ∀ e ∈ bondsIn XW, B.IsBond ⟨e.2, e.1, true⟩)
    (hx₀ : ∀ I ∈ W.2.intervals, ∀ μ, B.IsBond ⟨I.2.startSite (γ I.1), μ, true⟩)
    (hU : B.IsSlowGauge G (v • V).toConfig ζ
      (b * (C.toScales.spacing 0 / C.toScales.spacing (W.1 + 1 + m)))
      (b * (C.toScales.spacing 0 / C.toScales.spacing (W.1 + 1 + m)) ^ 2))
    (hτ : τ ≤ reductionThreshold ρ cg) (hb₀ : 0 ≤ b) (hb : b ≤ reductionThreshold ρ cg)
    (hδ : δ ≤ 1 / 2)
    (hD : B.side * (C.toScales.spacing 0 / C.toScales.spacing (W.1 + 1 + m)) ≤ 9 / 8 * δ)
    (hπ : ∀ i, 8 * (π i).repConst * τ ≤ 1) (ha₀ : 0 ≤ aW) (ha : aW ≤ ρ / 2)
    (hr₀ : 0 ≤ r) (hr : τ * ((C.L : ℝ) ^ m)⁻¹ ≤ r * aW)
    (hs : τ * ((C.L : ℝ) ^ m)⁻¹ ^ 2 ≤ s * aW) (hr₁ : 3 * r ≤ 1) (hsr : 2 * s ≤ 5 * r * δ) :
    ∃ q' A, CarriedStepBounds G C.toScales c.βd c.cF (W.1 + 1) (5 * r * δ * aW) (2 * s * aW)
      V.toConfig q' A ∧
        ‖F.insertion W (q.restrict (subset_univ XW)) 0‖ₑ ≤ 2 * ‖F.insertion W q' 0‖ₑ := by
  refine TermGroup.HasReducedPair.hasReducedPair ?_ h hW.1 hV
  exact TermGroup.hasReducedPair_of_isSlowGauge hW.2.2.1 hγ hq hc hn hXB hXb hx₀ hU hτ hb₀ hb
    hδ hD hπ ha₀ ha hr₀ hr hs hr₁ hsr

end Dressed

end CoreLean.WilsonLoop

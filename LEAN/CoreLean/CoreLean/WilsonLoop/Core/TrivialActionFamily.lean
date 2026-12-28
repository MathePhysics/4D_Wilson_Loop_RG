module

public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.MinimiserFamilyPairs
public import CoreLean.WilsonLoop.Core.PairAction
public import CoreLean.WilsonLoop.Core.TrivialLabelAction

@[expose] public section

/-!
# The action of the trivial term along a family of configurations

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii). Let `W(v)` be a holomorphic family of configurations with values in `G^c` whose pairs, and
those of its transforms by gauge transformations with values in `G`, are arguments of the terms (`CoreTerm.ReadsFamily`). Then the action of the term
without large-field regions (`TermAction.trivialAction`) is

* a continuous function of `v` (`CoreTerm.ReadsFamily.continuousOn_trivialAction`);
* invariant under the gauge transformations with values in `G` at the points at which `W(v)` has its values in `G`
  (`CoreTerm.ReadsFamily.trivialAction_gauge`).
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} [CompactSpace G.carrier] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- The gauge transformation `1` fixes every configuration. -/
theorem gauge_one_eq {m : ℕ} [NeZero m] (U : Config N m) : U.gauge 1 = U := by
  funext μ x
  show (1 : GLN) * U μ x * (1 : GLN)⁻¹ = U μ x
  rw [one_mul, inv_one, mul_one]

/-- **The second family of a density is regular on the classes `𝔒_j`** of pairs with gauge fields, and its sums are covariant there. -/
structure Density.SecondOn (ϱ : Density C G n) (c : DensityConstants C G) (𝔒 : (j : ℕ) → (hj : j ≤ C.k) → PairSetsOver N (C.pi j hj)) : Prop where
  regular : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (ϱ.couplings.Ec j hj).IsRegularAlong G (𝔒 j hj) (c.Ec j) c.κ
  sum : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (ϱ.couplings.Ec j hj).SumCovariant c.hG hj c.a₀v (overPairs (𝔒 j hj))

/-- **The terms of the trivial term are defined along a family of configurations** `W(v)`, `v ∈ O`: the pairs of the transforms of `W(v)` by the gauge
transformations with values in `G` lie in the sets of the regular terms of both kinds, the pairs of `W(v)` lie in the domains of the `𝐑`-terms which are
not collected, and the families of pairs which `W` gives belong to the classes `𝔒_j` of the regular terms of the second kind. -/
structure CoreTerm.ReadsFamily (t : CoreTerm C G n) (c : DensityConstants C G) (S : DensitySpaces N C)
    (𝔒 : (j : ℕ) → (hj : j ≤ C.k) → PairSetsOver N (C.pi j hj)) (W : V → Config N C.size) (O : Set V) : Prop where
  /-- The configurations have their values in `G^c`. -/
  mem_complexified : ∀ v ∈ O, ∀ μ x, W v μ x ∈ G.complexified
  /-- The configurations depend holomorphically on the parameter. -/
  analytic : ∀ v ∈ O, ∀ μ x, AnalyticAt ℂ (fun v => (W v μ x : Matrix (Fin N) (Fin N) ℂ)) v
  /-- The pairs lie in the sets of the regular terms. -/
  mem_regular : ∀ v ∈ O, ∀ w : Site C.size → GLN, (∀ x, w x ∈ G.carrier) → ∀ j : Fin n, ∀ X ∈ domains (C.pi (j + 1) (t.label.succ_le_k j)).num,
    PairOn.ofCurrent (C.spacing 0) c.hG _ ((W v).gauge w) ∈ S.regularPairs c (j + 1) (t.label.succ_le_k j) X
  /-- The pairs lie in the sets of the regular terms of the second kind. -/
  mem_derived : ∀ v ∈ O, ∀ w : Site C.size → GLN, (∀ x, w x ∈ G.carrier) → ∀ j : Fin n, ∀ X ∈ domains (C.pi (j + 1) (t.label.succ_le_k j)).num,
    PairOn.ofCurrent (C.spacing 0) c.hG _ ((W v).gauge w) ∈ overPairs (𝔒 (j + 1) (t.label.succ_le_k j)) X
  /-- The families of pairs belong to the classes. -/
  families : ∀ j : Fin n, ∀ X ∈ domains (C.pi (j + 1) (t.label.succ_le_k j)).num,
    linearFamilies (fun v => PairOn.ofCurrent (C.spacing 0) c.hG _ (W v)) O ⊆
      {φ | ∃ U, ∀ w ∈ φ.domain, (φ.toFun w, U) ∈ 𝔒 (j + 1) (t.label.succ_le_k j) X}
  /-- The pairs lie in the domains of the `𝐑`-terms which are not collected. -/
  mem_rTerm : ∀ v ∈ O, ∀ j : Fin n, n < c.collection.collectScale C (j + 1) → ∀ X ∈ domains (C.pi (j + 1) (t.label.succ_le_k j)).num,
    PairOn.ofCurrent (C.spacing 0) c.hG _ (W v) ∈ (t.rFamily j).domain X

/-- The action of a term without large-field regions, at the numbers of the density. -/
abbrev CoreTerm.trivialAction (t : CoreTerm C G n) (c : DensityConstants C G) (D : DensityCouplings N C) (U : Config N C.size) : ℂ :=
  t.action.trivialAction D t.label c.collection (C.spacing 0) c.hG U

/-- **The sum of the `𝐑`-terms of the scale `j + 1`** over the domains at a configuration: `Σ_{j+1}(U) = ∑_X 𝐑^{(j+1)}(X, U)` (Core, proof of
`lem:collected-terms`(iii)). -/
def CoreTerm.rSum (t : CoreTerm C G n) (c : DensityConstants C G) (j : Fin n) (U : Config N C.size) : ℂ :=
  ∑ X ∈ domains (C.pi (j + 1) (t.label.succ_le_k j)).num, t.action.R (j + 1) (t.label.succ_le_k j) X (PairOn.ofCurrent (C.spacing 0) c.hG _ U)

/-- The action of the trivial term in terms of the sums of its families. -/
theorem CoreTerm.trivialAction_eq (t : CoreTerm C G n) (c : DensityConstants C G) (D : DensityCouplings N C) (U : Config N C.size) :
    t.trivialAction c D U = -(((D.coupling n ^ 2)⁻¹ : ℝ) : ℂ) * weightedAction (fun _ => 1) U +
      ∑ j : Fin n, (∑ z, (D.E (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0) c.hG univ U z +
        ∑ z, (D.Ec (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0) c.hG univ U z -
          ((D.β (j + 1) + D.βc (j + 1) : ℝ) : ℂ) * weightedAction (fun _ => 1) U) +
      ∑ j : Fin n, (if n < c.collection.collectScale C (j + 1) then t.rSum c j U else 0) := by
  unfold CoreTerm.trivialAction TermAction.trivialAction CoreTerm.rSum
  simp only [sum_add_distrib]

namespace CoreTerm.ReadsFamily

variable {t : CoreTerm C G n} {c : DensityConstants C G} {S : DensitySpaces N C} {𝔒 : (j : ℕ) → (hj : j ≤ C.k) → PairSetsOver N (C.pi j hj)} {W : V → Config N C.size} {O : Set V} {ϱ : Density C G n}

/-- **The action of the trivial term is continuous along the family.** -/
theorem continuousOn_trivialAction [FiniteDimensional ℂ V] (h : t.ReadsFamily c S 𝔒 W O) (hO : IsOpen O) (hϱ : ϱ.IsDensity c S) (hsec : ϱ.SecondOn c 𝔒)
    (ht : t.IsDensityTerm c ϱ.couplings S) : ContinuousOn (fun v => t.trivialAction c ϱ.couplings (W v)) O := by
  have hW : ContinuousOn W O := continuousOn_pi.2 fun μ => continuousOn_pi.2 fun x => fun v hv =>
    (Units.isOpenEmbedding_val.isEmbedding.continuousWithinAt_iff).2 (h.analytic v hv μ x).continuousAt.continuousWithinAt
  have hA : ContinuousOn (fun v => weightedAction (fun _ => 1) (W v)) O := (continuous_weightedAction (N := N) _).comp_continuousOn hW
  have h1 : ∀ v ∈ O, ∀ X, (∀ x, (1 : Site C.size → GLN) x ∈ G.carrier) ∧
      PairOn.ofCurrent (C.spacing 0) c.hG X ((W v).gauge 1) = PairOn.ofCurrent (C.spacing 0) c.hG X (W v) := fun v _ X =>
    ⟨fun _ => G.carrier.one_mem, by rw [gauge_one_eq]⟩
  refine ((continuousOn_const.mul hA).add (continuousOn_finsetSum _ fun j _ => ContinuousOn.sub (continuousOn_finsetSum _ fun z _ =>
    ContinuousOn.add (continuousOn_finsetSum _ fun X hX => ?_) (continuousOn_finsetSum _ fun X hX => ?_)) (continuousOn_const.mul hA))).add
    (continuousOn_finsetSum _ fun j _ => ?_)
  · have hX1 := (mem_filter.1 hX).1
    have hE := (hϱ.regular (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt).holomorphicNear X hX1 z (mem_filter.1 hX).2.1
    refine (hE.holomorphicOn.holomorphicAlong (𝒜 := Set.univ)).continuousOn_ofCurrent _ c.hG hO h.analytic h.mem_complexified (fun v hv => ?_)
      (Set.subset_univ _)
    rw [← (h1 v hv _).2]
    exact h.mem_regular v hv 1 (h1 v hv univ).1 j X hX1
  · have hX1 := (mem_filter.1 hX).1
    have hE := (hsec.regular (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt).along hX1 (mem_filter.1 hX).2.1
    refine hE.continuousOn_ofCurrent _ c.hG hO h.analytic h.mem_complexified (fun v hv => ?_) (h.families j X hX1)
    rw [← (h1 v hv _).2]
    exact h.mem_derived v hv 1 (h1 v hv univ).1 j X hX1
  · split_ifs with hj
    · refine continuousOn_finsetSum _ fun X hX => ?_
      exact ((ht.rTerm j).holomorphicAlong X hX).continuousOn_ofCurrent _ c.hG hO h.analytic h.mem_complexified
        (fun v hv => h.mem_rTerm v hv j hj X hX) (Set.subset_univ _)
    · exact continuousOn_const

/-- The sums of the regular terms of the first kind are gauge invariant at the configurations of the family with values in `G`. -/
theorem sum_E_gauge (h : t.ReadsFamily c S 𝔒 W O) {v : V} (hv : v ∈ O)
    {w : Site C.size → GLN} (hw : ∀ x, w x ∈ G.carrier) (hϱ : ϱ.IsDensity c S) (j : Fin n) :
    ∑ z, (ϱ.couplings.E (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0) c.hG univ ((W v).gauge w) z =
      ∑ z, (ϱ.couplings.E (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0) c.hG univ (W v) z := by
  refine sum_congr rfl fun z _ => sum_congr rfl fun X hX => ?_
  have hX1 := (mem_filter.1 hX).1
  rw [PairOn.ofCurrent_gauge_of_mem_carrier _ c.hG _ hw]
  refine (hϱ.regular (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt).gauge_invariant X hX1 z (mem_filter.1 hX).2.1 _ ?_ w hw
  have h1 := h.mem_regular v hv 1 (fun _ => G.carrier.one_mem) j X hX1
  rwa [gauge_one_eq] at h1

/-- The sums of the regular terms of the second kind are gauge invariant at the configurations of the family with values in `G`. -/
theorem sum_Ec_gauge (h : t.ReadsFamily c S 𝔒 W O) {v : V} (hv : v ∈ O) (hWv : LatticeKappa.IsGField G (W v))
    {w : Site C.size → GLN} (hw : ∀ x, w x ∈ G.carrier) (hsec : ϱ.SecondOn c 𝔒) (j : Fin n) :
    ∑ z, (ϱ.couplings.Ec (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0) c.hG univ ((W v).gauge w) z =
      ∑ z, (ϱ.couplings.Ec (j + 1) (t.label.succ_le_k j)).sumIn (C.spacing 0) c.hG univ (W v) z := by
  refine sum_congr rfl fun z _ => sum_congr rfl fun X hX => ?_
  have hX1 := (mem_filter.1 hX).1
  have h2 := h.mem_derived v hv w hw j X hX1
  rw [PairOn.ofCurrent_gauge_of_mem_carrier _ c.hG _ hw] at h2 ⊢
  refine (hsec.regular (j + 1) (t.label.succ_le_k j) (Nat.succ_pos _) j.isLt).gauge_invariant X hX1 z (mem_filter.1 hX).2.1 _ ?_
    (PairOn.isReal_ofCurrent c.hG (Complex.ofReal_im _) hWv) w hw h2
  have h1 := h.mem_derived v hv 1 (fun _ => G.carrier.one_mem) j X hX1
  rwa [gauge_one_eq] at h1

/-- The sums of the `𝐑`-terms which are not collected are gauge invariant at the configurations of the family with values in `G`. -/
theorem rSum_gauge (h : t.ReadsFamily c S 𝔒 W O) {v : V} (hv : v ∈ O) (hWv : LatticeKappa.IsGField G (W v))
    {w : Site C.size → GLN} (hw : ∀ x, w x ∈ G.carrier) (ht : t.IsDensityTerm c ϱ.couplings S) (j : Fin n) (hj : n < c.collection.collectScale C (j + 1)) :
    t.rSum c j ((W v).gauge w) = t.rSum c j (W v) := by
  refine sum_congr rfl fun X hX => ?_
  rw [PairOn.ofCurrent_gauge_of_mem_carrier _ c.hG _ hw]
  exact (ht.rTerm j).gauge_invariant X hX _ (h.mem_rTerm v hv j hj X hX) (PairOn.isReal_ofCurrent c.hG (Complex.ofReal_im _) hWv) w hw

/-- **The action of the trivial term is gauge invariant** at the configurations of the family with values in `G`. -/
theorem trivialAction_gauge (h : t.ReadsFamily c S 𝔒 W O) {v : V} (hv : v ∈ O) (hWv : LatticeKappa.IsGField G (W v))
    {w : Site C.size → GLN} (hw : ∀ x, w x ∈ G.carrier) (hϱ : ϱ.IsDensity c S) (hsec : ϱ.SecondOn c 𝔒) (ht : t.IsDensityTerm c ϱ.couplings S) :
    t.trivialAction c ϱ.couplings ((W v).gauge w) = t.trivialAction c ϱ.couplings (W v) := by
  rw [CoreTerm.trivialAction_eq, CoreTerm.trivialAction_eq, weightedAction_gauge]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => ?_)) (sum_congr rfl fun j _ => ?_)
  · rw [h.sum_E_gauge hv hw hϱ j, h.sum_Ec_gauge hv hWv hw hsec j]
  · split_ifs with hj
    · exact h.rSum_gauge hv hWv hw ht j hj
    · rfl

end CoreTerm.ReadsFamily

end CoreLean.WilsonLoop

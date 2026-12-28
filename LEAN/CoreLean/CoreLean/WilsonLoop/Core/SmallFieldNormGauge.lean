module

public import CoreLean.WilsonLoop.Core.PairSpaceGauge
public import CoreLean.DT2

/-!
# The gauge invariance of the norms of the small fields on a set

Upstream's norms of the forms on a set `X` of the torus (`CoreLean/RetainedPairGeometry.lean`:
the suprema `sup0On`, `sup1On`, `sup2On`, `supInteriorOn`, `supGradOn` and the Hölder numbers
`holder0On`, `holder2On`, `holderGradOn` of `eq:holder`) are invariant under the unitary gauge
transformations (Core `lem:norms`(iii), `lem:covariance`): `Ad_u` is an isometry of the operator
norm for unitary `u`, the first differences are covariant, and the transports along a path from
`x` to `x'` become `u(x) U(γ) u(x')⁻¹`.  Hence the three bounds `FieldBounds` of
`eq:direct-field` (`cor:direct-terms`) are invariant.

## Main statements

* `CoreLean.Transports.gradU_gauge`: `∇_{U^u} (Ad_u c) = Ad_u (∇_U c)`.
* `CoreLean.RetainedSmallField.holderNormOn_gauge_of_unitary`: the restricted Hölder number is
  invariant under a gauge transformation which is unitary at the first sites of its pairs.
* `CoreLean.RetainedSmallField.sup0On_AdF0`, `sup1On_AdF1`, `sup2On_AdF2`, `supInteriorOn_AdF1`,
  `supGradOn_gauge`, `holder0On_gauge`, `holder2On_gauge`, `holderGradOn_gauge`: the invariance of
  each norm on a set under a unitary gauge transformation.
* `CoreLean.RetainedSmallField.FieldBounds.gauge_of_unitary`: the bounds `eq:direct-field` of a
  form at `U` are those of `Ad_u` of it at `U^u`, for a unitary `u`.  Upstream's
  `FieldBounds.gauge` (`CoreLean/LAKGaugeReal.lean`) is the version for a gauge field which agrees
  with `U^u` on the bonds of the set, for `u` with values in `G`.

## References

* Core `lem:norms`(iii), `lem:covariance`(ii), `eq:holder`, `eq:direct-field`,
  `cor:direct-terms`.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Transports

/-- **The first differences are covariant** (Core, `lem:covariance`(ii)):
`∇_{U^u} (Ad_u c) = Ad_u (∇_U c)`, componentwise `Dfw_gauge`. -/
theorem gradU_gauge {n : ℕ} [NeZero n] {U : Config N n} {c : Form1 N n} (a : ℂ) (u : Site n → GLN)
    (i : Fin 4 × Fin 4) (x : Site n) :
    gradU a (U.gauge u) (AdF1 u c) i x = Ad (u x) (gradU a U c i x) :=
  congrFun (Dfw_gauge a U u i.1 (c i.2)) x

end Transports

namespace RetainedSmallField

open Lattices Transports WilsonLoop PairConcrete

/-- **The Hölder number `eq:holder` for the pairs with the property `P` is invariant under a gauge
transformation which is unitary at the first sites of these pairs.**  Upstream's
`RetainedSmallField.holderNormOn_gauge_unitary` asks this at every site. -/
theorem holderNormOn_gauge_of_unitary {n : ℕ} [NeZero n] {ι : Type*} (L j : ℕ) (U : Config N n)
    {u : Site n → GLN} (β : ℝ) (f : ι → Site n → Mat) {P : ι → Site n → Site n → Prop}
    (hu : ∀ i x x', P i x x' → (u x : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    holderNormOn L j (U.gauge u) β (fun i x ↦ Ad (u x) (f i x)) P = holderNormOn L j U β f P := by
  refine congrArg sSup (Set.ext fun t ↦ exists₄_congr fun i x x' γ ↦
    and_congr_right fun hP ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun hγ ↦ ?_)
  rw [Ad_hol_gauge_sub hγ.isPathFromTo, SupportCont.opNorm_Ad_unitary (hu i x x' hP)]

variable {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- **`‖ψ‖_∞` on `X` is invariant under a unitary gauge transformation.** -/
theorem sup0On_AdF0 {u : Fine → GLN} (hu : ∀ x, (u x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (ψ : Form0 N (SequenceAverages.N0 S)) : sup0On S X (AdF0 u ψ) = sup0On S X ψ :=
  congrArg (supOn _) (funext fun x ↦ SupportCont.opNorm_Ad_unitary (hu x) _)

/-- **`‖A‖_∞` on the bonds of `X` is invariant under a unitary gauge transformation.** -/
theorem sup1On_AdF1 {u : Fine → GLN} (hu : ∀ x, (u x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (A : Form1 N (SequenceAverages.N0 S)) : sup1On S X (AdF1 u A) = sup1On S X A :=
  congrArg (supOn _) (funext fun q ↦ SupportCont.opNorm_Ad_unitary (hu q.2) _)

/-- **`‖K‖_∞` on the plaquettes of `X` is invariant under a unitary gauge transformation.** -/
theorem sup2On_AdF2 {u : Fine → GLN} (hu : ∀ x, (u x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (K : Form2 N (SequenceAverages.N0 S)) : sup2On S X (AdF2 u K) = sup2On S X K :=
  congrArg (supOn _) (funext fun q ↦ SupportCont.opNorm_Ad_unitary (hu q.2.2) _)

/-- **`‖p‖_∞` on the interior bonds of `X` is invariant under a unitary gauge
transformation.** -/
theorem supInteriorOn_AdF1 {u : Fine → GLN} (hu : ∀ x, (u x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (p : Form1 N (SequenceAverages.N0 S)) : supInteriorOn S X (AdF1 u p) = supInteriorOn S X p :=
  congrArg (supOn _) (funext fun q ↦ SupportCont.opNorm_Ad_unitary (hu q.2) _)

/-- **`‖∇_UA‖_∞` on `X` is invariant under a unitary gauge transformation** of `U` and `A`. -/
theorem supGradOn_gauge {u : Fine → GLN} (hu : ∀ x, (u x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (U : Cfg) (A : Form1 N (SequenceAverages.N0 S)) :
    supGradOn S X (U.gauge u) (AdF1 u A) = supGradOn S X U A :=
  congrArg (supOn _) (funext fun q ↦ by
    rw [gradU_gauge, SupportCont.opNorm_Ad_unitary (hu q.2.2)])

/-- **`‖ψ‖^{(j)}_{β,X}` is invariant under a unitary gauge transformation** of `U` and `ψ`. -/
theorem holder0On_gauge {u : Fine → GLN} (hu : ∀ x, (u x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (j : ℕ) (U : Cfg) (β : ℝ) (ψ : Form0 N (SequenceAverages.N0 S)) :
    holder0On S X j (U.gauge u) β (AdF0 u ψ) = holder0On S X j U β ψ :=
  holderNormOn_gauge_of_unitary S.L j U β (fun _ ↦ ψ) fun _ x _ _ ↦ hu x

/-- **`‖K‖^{(j)}_{β,X}` is invariant under a unitary gauge transformation** of `U` and `K`. -/
theorem holder2On_gauge {u : Fine → GLN} (hu : ∀ x, (u x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (j : ℕ) (U : Cfg) (β : ℝ) (K : Form2 N (SequenceAverages.N0 S)) :
    holder2On S X j (U.gauge u) β (AdF2 u K) = holder2On S X j U β K :=
  holderNormOn_gauge_of_unitary S.L j U β (fun q : Fin 4 × Fin 4 ↦ K q.1 q.2)
    fun _ x _ _ ↦ hu x

/-- **`‖∇_UA‖^{(j)}_{β,X}` is invariant under a unitary gauge transformation** of `U` and
`A`. -/
theorem holderGradOn_gauge {u : Fine → GLN} (hu : ∀ x, (u x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (j : ℕ) (U : Cfg) (β : ℝ) (A : Form1 N (SequenceAverages.N0 S)) :
    holderGradOn S X j (U.gauge u) β (AdF1 u A) = holderGradOn S X j U β A := by
  rw [holderGradOn, holderGradOn,
    show gradU (aC S) (U.gauge u) (AdF1 u A) = fun q x ↦ Ad (u x) (gradU (aC S) U A q x) from
      funext₂ fun q x ↦ gradU_gauge _ u q x]
  exact holderNormOn_gauge_of_unitary S.L j U β _ fun _ x _ _ ↦ hu x

/-- **The bounds `eq:direct-field` are invariant under a unitary gauge transformation**
(`cor:direct-terms`): those of `H` at `U` are those of `Ad_u H` at `U^u`. -/
theorem FieldBounds.gauge_of_unitary {j : ℕ} {U : Cfg} {βd h : ℝ}
    {H : Form1 N (SequenceAverages.N0 S)} (hF : FieldBounds S X j U βd h H) {u : Fine → GLN}
    (hu : ∀ x, (u x : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    FieldBounds S X j (U.gauge u) βd h (AdF1 u H) where
  sup := by rw [sup1On_AdF1 hu]; exact hF.sup
  grad := by rw [supGradOn_gauge hu]; exact hF.grad
  holder := by rw [holderGradOn_gauge hu]; exact hF.holder

end RetainedSmallField

end CoreLean

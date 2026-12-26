module

public import CoreLean.PairDirichletQuadraticAnalytic
public import CoreLean.RemainderAnalytic
public import CoreLean.WilsonLoop.Core.CurrentTaylor
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MemSubmoduleReal
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp

/-!
# The recursion of the second-order part of the averages at a configuration

The dimensionless forms `B^{(j)}` of the sequence of averages at a configuration `U` are iterated
relative averages of one step, `B^{(j+1)} = Φ_{V_j}(B^{(j)})` at the averaged configuration
`V_j = M^j(U)`.  The second derivatives at `0` therefore satisfy
`D²B^{(j+1)} = D²Φ_{V_j} [DB^{(j)} ·, DB^{(j)} ·] + DΦ_{V_j} D²B^{(j)}`, with
`DΦ_{V_j}(0) = L Q(V_j)` the linear average of one step.  At a bond, `D²Φ_V(0)` is one bilinear
function of the values of the two forms at the bonds of a finite stencil; the function depends on
the values of `V` at the bonds of the stencil only, and is the same for all the levels and tori.

## Main definitions

* `MultiscaleAverages.stepSlots`: the values of a form at the bonds of the stencil of a step.
* `relLogCoeff h V`: the relative average at a configuration `V` of the reference torus.
* `IsRealStep`: the step at `V` is analytic at `0`, and its first two derivatives preserve `𝔤`.

## Main statements

* `MultiscaleAverages.fderiv_fderiv_Phi_apply`: the second derivative of one step.
* `PairConcrete.fderiv_fderiv_Bseq_succ_apply`: the recursion.
* `exists_pos_forall_isRealStep`: the steps at `e^{iz}` are real for `z` near `0`.
* `PairConcrete.fderiv_fderiv_Bseq_mem_lie`: the second derivative of `B^{(j)}` preserves `𝔤`.

## References

* Core `prop:relative-average`(i), (vii), (viii), `eq:composite-linear-part`,
  `def:landau-operators`(iii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open AverageHolo GaugeGroup LatticePaths MultiscaleAverages RelativeAverage RemainderLink WilsonLoop

variable {N : ℕ} {h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### One step -/

/-- **The relative average at a configuration `V` of the reference torus**, at its base point (Core
`prop:relative-average`(viii)): `(1/i) log 𝓜_V(Z)(0, Le_μ)` as a function of the values `Z` of the
form at the bonds of the reference torus.  At `V = 1` it is `relLogOneCoeff`. -/
def WilsonLoop.relLogCoeff (h : ℕ) (V : Config N (4 * h + 2)) (d : Fin 4 × Unit)
    (Z : Fin 4 × Site (4 * h + 2) → Mat) : Mat :=
  relLog V (fun ν z ↦ Z (ν, z)) 0 d.1 h

variable (N h m k j) in
/-- The values of a form on the bonds of the stencil of one step, at the bond of the coarser
lattice with the initial site `y`. -/
def MultiscaleAverages.stepSlots (y : Site (nn h m k (j + 1))) :
    Form1 N (nn h m k j) →L[ℂ] (Fin 4 × Site (4 * h + 2) → Matrix (Fin N) (Fin N) ℂ) :=
  ContinuousLinearMap.pi fun s ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (nn h m k j) ↦ Mat)
      (ofs (up h m k j y) (AxialReference.rep (0 : Site (4 * h + 2)) h s.2))).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site (nn h m k j) → Mat) s.1)

@[simp]
theorem MultiscaleAverages.stepSlots_apply (y : Site (nn h m k (j + 1)))
    (B : Form1 N (nn h m k j)) (s : Fin 4 × Site (4 * h + 2)) :
    stepSlots N h m k j y B s =
      B s.1 (ofs (up h m k j y) (AxialReference.rep (0 : Site (4 * h + 2)) h s.2)) :=
  rfl

/-- **One step through the reference torus** (Core `prop:relative-average`(viii)). -/
theorem MultiscaleAverages.Phi_apply (V : Config N (nn h m k j)) (B : Form1 N (nn h m k j))
    (κ : Fin 4) (y : Site (nn h m k (j + 1))) :
    Phi h m k j V B κ y =
      relLogCoeff h (refConfig h V (up h m k j y)) (κ, ()) (stepSlots N h m k j y B) := by
  rw [Phi, relLog, relAvg_reference]
  rfl

/-- **The second derivative of one step** (Core `prop:relative-average`(viii)): at a bond it is that
of the relative average of the reference torus, on the values of the two forms at the bonds of the
stencil. -/
theorem MultiscaleAverages.fderiv_fderiv_Phi_apply {V : Config N (nn h m k j)}
    (hV : AnLevel V h) {κ : Fin 4} {y : Site (nn h m k (j + 1))}
    (hr : AnalyticAt ℂ (relLogCoeff h (refConfig h V (up h m k j y)) (κ, ())) 0)
    (B B' : Form1 N (nn h m k j)) :
    fderiv ℂ (fderiv ℂ (Phi h m k j V)) 0 B B' κ y =
      fderiv ℂ (fderiv ℂ (relLogCoeff h (refConfig h V (up h m k j y)) (κ, ()))) 0
        (stepSlots N h m k j y B) (stepSlots N h m k j y B') := by
  let e : Form1 N (nn h m k (j + 1)) →L[ℂ] Mat :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (nn h m k (j + 1)) ↦ Mat) y).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site (nn h m k (j + 1)) → Mat) κ)
  have h1 := e.fderiv_fderiv_comp_left_apply (Phi_analyticAt h m k j hV).contDiffAt B B'
  have h2 := (stepSlots N h m k j y).fderiv_fderiv_comp_right_apply (x := 0)
    (g := relLogCoeff h (refConfig h V (up h m k j y)) (κ, ()))
    (by rw [map_zero]; exact hr.contDiffAt) B B'
  rw [map_zero] at h2
  have he : (fun A ↦ e (Phi h m k j V A)) = fun A ↦
      relLogCoeff h (refConfig h V (up h m k j y)) (κ, ()) (stepSlots N h m k j y A) :=
    funext fun A ↦ Phi_apply V A κ y
  rw [he] at h1
  exact h1.symm.trans h2

/-! ### The sequence -/

namespace PairConcrete

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U : Config N (nn h m k 0)}

/-- **The recursion of the second-order parts of the averages** (Core `eq:composite-linear-part`,
`def:landau-operators`(iii)): the second derivative of one step on the linear averages of the two
forms, and the linear average of one step of the second-order part. -/
theorem fderiv_fderiv_Bseq_succ_apply {j : ℕ}
    (hU : ∀ i ≤ j, AnLevel (Mpow h m k inN log U i) h) (B B' : Form1 N (nn h m k 0)) :
    fderiv ℂ (fderiv ℂ fun B : Form1 N (nn h m k 0) ↦ Bseq h m k inN log U B (j + 1)) 0 B B' =
      fderiv ℂ (fderiv ℂ (Phi h m k j (Mpow h m k inN log U j))) 0
          (((2 * h + 1 : ℕ) : ℂ) ^ j • Qcomp h m k inN log U j B)
          (((2 * h + 1 : ℕ) : ℂ) ^ j • Qcomp h m k inN log U j B') +
        ((2 * h + 1 : ℕ) : ℂ) • Qstep h m k j (Mpow h m k inN log U j) (fderiv ℂ (fderiv ℂ
          fun B : Form1 N (nn h m k 0) ↦ Bseq h m k inN log U B j) 0 B B') := by
  have h0 := Bseq_zero h m k inN log U j
  have key := fderiv_fderiv_comp_apply (f := Phi h m k j (Mpow h m k inN log U j))
    (g := fun B : Form1 N (nn h m k 0) ↦ Bseq h m k inN log U B j) (x := 0)
    (by rw [h0]; exact (Phi_analyticAt h m k j (hU j le_rfl)).contDiffAt)
    (Bseq_analyticAt h m k inN log U j (fun i hi ↦ hU i hi.le) j le_rfl).contDiffAt B B'
  rw [h0, (Bseq_hasFDerivAt h m k inN log U j (fun i hi ↦ (hU i hi.le).diffLevel) j le_rfl).fderiv,
    (Phi_hasFDerivAt h m k j (hU j le_rfl).diffLevel).fderiv] at key
  exact key

end PairConcrete

/-! ### The values in `𝔤` -/

variable {G : GaugeGroup N}

variable (h G) in
/-- **The step at the configuration `V` is real** (Core `prop:relative-average`(i), (vii)): it is
analytic at `0`, and its first two derivatives at `0` map the `𝔤`-valued forms to `𝔤`-valued
ones. -/
structure IsRealStep (V : Config N (nn h m k j)) : Prop where
  anLevel : AnLevel V h
  Qstep_mem_lie : ∀ B : Form1 N (nn h m k j), (∀ μ x, B μ x ∈ G.lie) →
    ∀ μ x, Qstep h m k j V B μ x ∈ G.lie
  fderiv_fderiv_Phi_mem_lie : ∀ B B' : Form1 N (nn h m k j), (∀ μ x, B μ x ∈ G.lie) →
    (∀ μ x, B' μ x ∈ G.lie) → ∀ μ x, fderiv ℂ (fderiv ℂ (Phi h m k j V)) 0 B B' μ x ∈ G.lie

namespace PairConcrete

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U : Config N (nn h m k 0)} {J : ℕ}

/-- The linear averages preserve `𝔤` where the steps do. -/
theorem Qcomp_mem_lie (hU : ∀ i < J, IsRealStep h G (Mpow h m k inN log U i))
    {B : Form1 N (nn h m k 0)} (hB : ∀ μ x, B μ x ∈ G.lie) {j : ℕ} (hj : j ≤ J) (μ : Fin 4)
    (x : Site (nn h m k j)) : Qcomp h m k inN log U j B μ x ∈ G.lie := by
  induction j generalizing μ with
  | zero => simpa [Qcomp_zero] using hB μ x
  | succ j ih =>
    rw [Qcomp_succ, LinearMap.comp_apply]
    exact (hU j hj).Qstep_mem_lie _ (fun μ x ↦ ih (by omega) μ x) μ x

/-- **The second-order parts of the averages preserve `𝔤`** (Core `def:landau-operators`(iii)) where
the steps are real. -/
theorem fderiv_fderiv_Bseq_mem_lie (hG : G.LieInput)
    (hU : ∀ i < J, IsRealStep h G (Mpow h m k inN log U i)) {B B' : Form1 N (nn h m k 0)}
    (hB : ∀ μ x, B μ x ∈ G.lie) (hB' : ∀ μ x, B' μ x ∈ G.lie) {j : ℕ} (hj : j ≤ J) (κ : Fin 4)
    (y : Site (nn h m k j)) :
    fderiv ℂ (fderiv ℂ fun B : Form1 N (nn h m k 0) ↦ Bseq h m k inN log U B j) 0 B B' κ y ∈
      G.lie := by
  induction j generalizing κ with
  | zero =>
    have : (fderiv ℂ fun B : Form1 N (nn h m k 0) ↦ Bseq h m k inN log U B 0) =
        fun _ ↦ ContinuousLinearMap.id ℂ _ := funext fun _ ↦ fderiv_id
    rw [this]
    simp [G.zero_mem_lie]
  | succ j ih =>
    rw [fderiv_fderiv_Bseq_succ_apply fun i hi ↦ (hU i (by omega)).anLevel]
    have hQ {B : Form1 N (nn h m k 0)} (hB : ∀ μ x, B μ x ∈ G.lie) (μ : Fin 4)
        (x : Site (nn h m k j)) :
        (((2 * h + 1 : ℕ) : ℂ) ^ j • Qcomp h m k inN log U j B) μ x ∈ G.lie := by
      rw [← Nat.cast_pow]
      exact G.natCast_smul_mem_lie (Qcomp_mem_lie hU hB (by omega) μ x) _
    refine (GaugeGroup.lieSubmodule hG).add_mem ?_ ?_
    · exact (hU j hj).fderiv_fderiv_Phi_mem_lie _ _ (fun μ x ↦ hQ hB μ x) (fun μ x ↦ hQ hB' μ x) κ y
    · exact G.natCast_smul_mem_lie ((hU j hj).Qstep_mem_lie _ (fun μ x ↦ ih (by omega) μ x) κ y) _

end PairConcrete

/-! ### The steps near the trivial configuration -/

/-- The configuration `e^{iz}` as upstream's `𝐔_X`. -/
theorem WilsonLoop.toConfig_expField_one_eq_UX {n : ℕ} [NeZero n] [NeZero N] (hG : G.LieInput)
    (z : Fin 4 × Site n → LieSpace hG) :
    (expField hG 1 z).toConfig = UX (valForm hG z) := by
  funext μ x
  rw [toConfig_expField_one_apply]
  simp [UX, moveC, oneC, valForm_apply]

/-- **The relative average of the reference torus is jointly analytic** in the exponent of the
configuration and the form (Core `prop:relative-average`(i)). -/
theorem WilsonLoop.analyticAt_relLogCoeff_UX (h : ℕ) (d : Fin 4 × Unit) :
    AnalyticAt ℂ (fun q : (Fin 4 → Site (4 * h + 2) → Mat) × (Fin 4 × Site (4 * h + 2) → Mat) ↦
      relLogCoeff h (UX q.1) d q.2) 0 := by
  let e : (Fin 4 × Site (4 * h + 2) → Mat) →L[ℂ] (Fin 4 → Site (4 * h + 2) → Mat) :=
    ContinuousLinearMap.pi fun ν ↦ ContinuousLinearMap.pi fun z ↦
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 × Site (4 * h + 2) ↦ Mat) (ν, z)
  have key := SFAnalytic.relLog_pair_analyticAt (N := N) (n := 4 * h + 2) (h := h) (y := 0)
    (μ := d.1) (p₀ := 0) (fun X : Fin 4 → Site (4 * h + 2) → Mat ↦ UX X)
    (fun μ z ↦ (moveC_analyticAt (oneC (N := N)) 0 μ z))
    (by rw [UX_zero]; exact goodAt_oneC _ h) (by rw [UX_zero]; exact goodAt_oneC _ h)
    (by rw [UX_zero]; exact loopsGood_oneC _ _ h)
  exact AnalyticAt.comp_of_eq (f := fun q : (Fin 4 → Site (4 * h + 2) → Mat) ×
    (Fin 4 × Site (4 * h + 2) → Mat) ↦ (q.1, e q.2)) key
    (analyticAt_fst.prod ((e.comp (ContinuousLinearMap.snd ℂ (Fin 4 → Site (4 * h + 2) → Mat)
      (Fin 4 × Site (4 * h + 2) → Mat))).analyticAt 0)) (by simp)

/-- **The second derivative of the coefficients of one step preserves `𝔤`** at the configurations
`e^{iX}`, `X` with values in `𝔤` and small (Core `prop:relative-average`(vii),
`lem:average-domain`; upstream's `relLog_mem_lie_UX`). -/
theorem WilsonLoop.exists_pos_fderiv_fderiv_relLogCoeff_mem_lie [NeZero N] (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (d : Fin 4 × Unit) :
    ∃ c : ℝ, 0 < c ∧ ∀ X₀ : Fin 4 → Site (4 * h + 2) → Mat, (∀ ν z, X₀ ν z ∈ G.lie) → ‖X₀‖ < c →
      ∀ {X Y : Fin 4 × Site (4 * h + 2) → Mat}, (∀ s, X s ∈ G.lie) → (∀ s, Y s ∈ G.lie) →
        fderiv ℂ (fderiv ℂ (relLogCoeff h (UX X₀) d)) 0 X Y ∈ G.lie := by
  obtain ⟨c, hc, hmem⟩ := relLog_mem_lie_UX (N := N) G hGc h d.1
  refine ⟨c, hc, fun X₀ hX₀ hXc X Y hX hY ↦
    fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_add_mem (S := GaugeGroup.lieSubmodule hG)
      (GaugeGroup.isClosed_lie hGc) ?_⟩
  have hℓ : Continuous fun p : ℝ × ℝ ↦
      (0 : Fin 4 × Site (4 * h + 2) → Mat) + (p.1 : ℂ) • X + (p.2 : ℂ) • Y := by
    fun_prop
  have h0 : ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      ‖(0 : Fin 4 × Site (4 * h + 2) → Mat) + (p.1 : ℂ) • X + (p.2 : ℂ) • Y‖ < c :=
    hℓ.norm.continuousAt.eventually_lt_const (by simpa using hc)
  filter_upwards [h0] with p hp
  refine hmem (0 : Site (4 * h + 2)) X₀
    (fun ν z ↦ (0 + (p.1 : ℂ) • X + (p.2 : ℂ) • Y : Fin 4 × Site (4 * h + 2) → Mat) (ν, z))
    hX₀ (fun ν z ↦ ?_) hXc (lt_of_le_of_lt ?_ hp)
  · simp only [Pi.add_apply, zero_add, Pi.smul_apply]
    exact (GaugeGroup.lieSubmodule hG).add_mem
      (G.smul_mem_lie (hX (ν, z)) p.1) (G.smul_mem_lie (hY (ν, z)) p.2)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun ν ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun z ↦ norm_le_pi_norm _ (ν, z)

/-- The coefficients at `e^{iX}` are analytic at `0`, for `X` near `0`. -/
theorem WilsonLoop.exists_pos_analyticAt_relLogCoeff (h : ℕ) (d : Fin 4 × Unit) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : Fin 4 → Site (4 * h + 2) → Mat, ‖X‖ < c →
      AnalyticAt ℂ (relLogCoeff h (UX X) d) 0 := by
  obtain ⟨c, hc, hball⟩ := Metric.eventually_nhds_iff.1
    (analyticAt_relLogCoeff_UX (N := N) h d).eventually_analyticAt
  refine ⟨c, hc, fun X hX ↦ ?_⟩
  have key := hball (y := (X, 0)) (by
    rw [dist_zero_right, Prod.norm_def, norm_zero]
    exact max_lt hX hc)
  exact AnalyticAt.comp_of_eq (f := fun Z ↦ (X, Z)) key (analyticAt_const.prod analyticAt_id) rfl

/-- **The steps at the configurations `e^{iX}` are real for `X` near `0`** with values in `𝔤` (Core
`prop:relative-average`(i), (vii), (viii)): the bound depends on `h` and `G` only, not on the torus
or the level. -/
theorem exists_pos_forall_isRealStep [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ (∀ d, ∀ X : Fin 4 → Site (4 * h + 2) → Mat, ‖X‖ < c →
        AnalyticAt ℂ (relLogCoeff h (UX X) d) 0) ∧
      ∀ {m k j : ℕ} (X : Form1 N (nn h m k j)), (∀ μ x, X μ x ∈ G.lie) → ‖X‖ < c →
        IsRealStep h G (UX X) := by
  choose c₁ hc₁ h₁ using WilsonLoop.exists_pos_analyticAt_relLogCoeff (N := N) h
  choose c₂ hc₂ h₂ using WilsonLoop.exists_pos_fderiv_fderiv_relLogCoeff_mem_lie hG hGc h
  choose c₃ hc₃ h₃ using relLog_mem_lie_UX (N := N) G hGc h
  have hd (d : Fin 4 × Unit) : ∀ᶠ c : ℝ in 𝓝[>] 0, c ≤ c₁ d ∧ c ≤ c₂ d ∧ c ≤ c₃ d.1 := by
    filter_upwards [Ioo_mem_nhdsGT (hc₁ d), Ioo_mem_nhdsGT (hc₂ d), Ioo_mem_nhdsGT (hc₃ d.1)]
      with c h₁ h₂ h₃ using ⟨h₁.2.le, h₂.2.le, h₃.2.le⟩
  obtain ⟨c, hcd, hc⟩ := ((eventually_all.2 hd).and self_mem_nhdsWithin).exists
  refine ⟨c, hc, fun d X hX ↦ h₁ d X (hX.trans_le (hcd d).1), fun {m k j} X hX hXc ↦ ?_⟩
  have href (y : Site (nn h m k j)) : ‖refForm h X y‖ < c := (norm_refForm_le h y X).trans_lt hXc
  have hA : AnLevel (UX X) h := fun y κ ↦ by
    let T : (Fin 4 → Site (nn h m k j) → Mat) →L[ℂ] (Fin 4 × Site (4 * h + 2) → Mat) :=
      ContinuousLinearMap.pi fun s ↦ (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Site (4 * h + 2) ↦ Mat) s.2).comp ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin 4 ↦ Site (4 * h + 2) → Mat) s.1).comp (refFormL h y))
    have he : (fun B ↦ relLog (UX X) B y κ h) =
        fun B ↦ relLogCoeff h (UX (refForm h X y)) (κ, ()) (T B) :=
      funext fun B ↦ relLog_reference h X B y κ
    rw [he]
    exact (h₁ (κ, ()) _ ((href y).trans_le (hcd _).1)).comp_of_eq (T.analyticAt 0) (map_zero T)
  refine ⟨hA, fun B hB μ x ↦ QLie.Qlin_mem_lie hG hGc (fun B hB ↦ ?_) hB, fun B B' hB hB' μ x ↦ ?_⟩
  · have hℓ : Continuous fun t : ℝ ↦ ‖(t : ℂ) • B‖ := by fun_prop
    filter_upwards [hℓ.continuousAt.eventually_lt_const (by simpa using hc)]
      with t ht
    exact h₃ μ _ X _ hX (fun ν z ↦ G.smul_mem_lie (hB ν z) t) (hXc.trans_le (hcd (μ, ())).2.2)
      (ht.trans_le (hcd (μ, ())).2.2)
  · have hr := refConfig_UX h X (up h m k j x)
    rw [fderiv_fderiv_Phi_apply hA (by
      rw [hr]; exact h₁ _ _ ((href _).trans_le (hcd _).1)), hr]
    exact h₂ _ _ (fun ν z ↦ hX _ _) ((href _).trans_le (hcd (μ, ())).2.1) (fun s ↦ hB _ _)
      fun s ↦ hB' _ _

/-- The steps at the trivial configuration are real. -/
theorem isRealStep_one [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) :
    IsRealStep h G (1 : Config N (nn h m k j)) := by
  obtain ⟨c, hc, -, hreal⟩ := exists_pos_forall_isRealStep hG hGc h
  have key := hreal (m := m) (k := k) (j := j) 0 (fun _ _ ↦ G.zero_mem_lie) (norm_zero.trans_lt hc)
  rwa [UX_zero] at key

end CoreLean

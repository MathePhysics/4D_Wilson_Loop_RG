import CoreLean.WilsonLoop.Core.RelativeAverageContinuous
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochInvariants

/-!
# The operators of the levels at and near the trivial configuration

Supplement `S-sec:symbols`, "Cosets": "On a nonzero fibre at `U = 1`, `D` and `D̄` are injective".
At the trivial configuration the covariant derivative `D_1 λ = a⁻¹ (λ(x + e_μ) - λ(x))` is the
forward difference, whose kernel on the torus consists of the constants: a `0`-form invariant
under the unit translations is invariant under all of them (`periodic_of_periodic_unit`).  So the
kernel of the compression of `D_1` to the `𝔤`-valued forms consists of translation invariant
forms (`WilsonLoop.ker_compressForm01L2_D0L_one_le_invariants`), which are orthogonal to every
Bloch block of a pair `{𝒪, -𝒪}` with `𝒪 ≠ ℤψ₀`
(`Representation.IsUnitary.isOrtho_invariants_blochBlock`).  The covariant derivative is
continuous in the configuration (`SequenceOperators.continuous_D0L_apply`,
`WilsonLoop.tendsto_compressForm01L2_D0L_apply`), which carries injectivity on these blocks to
the configurations near `1`.

The steps `Q̃_j = L² Q(V)` of the levels are continuous in the configuration at the
configurations regular at their steps (`WilsonLoop.tendsto_compressForm1L2_Qstep_apply`, from
`MultiscaleAverages.continuousAt_Qstep_apply`).  At the trivial configuration `Q(1)` is the
straight average (Core `prop:relative-average`(v), `prop:momentum-space`(i)), which is onto
(`WilsonLoop.surjective_compressForm1L2_Qstep_one`, implicit in `prop:momentum-space`(iv); not
yet formalised); surjectivity then passes to the configurations near `1`.

## Main statements

* `CoreLean.periodic_of_periodic_unit`: a function on the torus periodic under the unit
  translations is periodic under every translation.
* `CoreLean.SequenceOperators.continuous_D0L_apply`: `D_V λ` is continuous in `V`.
* `CoreLean.WilsonLoop.tendsto_compressForm01L2_D0L_apply`: so is its compression to the
  `𝔤`-valued forms.
* `CoreLean.WilsonLoop.ker_compressForm01L2_D0L_one_le_invariants`: **the kernel of the forward
  difference on the `𝔤`-valued `0`-forms consists of translation invariant forms.**
* `CoreLean.WilsonLoop.tendsto_compressForm1L2_Qstep_apply`: the compressed step `L² Q(V)` is
  continuous in `V` at a configuration regular at its step.
* `CoreLean.WilsonLoop.surjective_compressForm1L2_Qstep_one`: the step at the trivial
  configuration is onto (sorried).

## References

* Supplement `S-sec:symbols` ("Cosets").
* Core `def:differences`, `prop:relative-average`(v), `prop:momentum-space`(i).
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A function on the torus periodic under the unit translations is periodic under every
translation**: the unit vectors generate `Site n` as an additive monoid. -/
theorem periodic_of_periodic_unit {α : Type*} {f : Site n → α}
    (h : ∀ μ, Function.Periodic f (unit n μ)) (t : Site n) : Function.Periodic f t := by
  let S : AddSubgroup (Site n) :=
    { carrier := {t | Function.Periodic f t}
      zero_mem' := fun x ↦ by rw [add_zero]
      add_mem' := fun {a b} ha hb x ↦ by
        change f (x + (a + b)) = f x
        rw [← add_assoc, hb, ha]
      neg_mem' := fun {a} ha x ↦ by
        change f (x + -a) = f x
        rw [← ha (x + -a), neg_add_cancel_right] }
  have hS : t ∈ S := by
    rw [← Finset.univ_sum_single t]
    refine S.sum_mem fun μ _ ↦ ?_
    have e : Pi.single μ (t μ) = ((t μ).cast : ℤ) • unit n μ := by
      rw [unit, ← Pi.single_smul, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast]
    rw [e]
    exact S.zsmul_mem (h μ) _
  exact hS

namespace SequenceOperators

/-- **The covariant derivative is continuous in the configuration**: `D_V λ`, with the
components `a⁻¹ (Ad_{V_μ(x)} λ(x + e_μ) - λ(x))`, is continuous in `V`. -/
theorem continuous_D0L_apply [NeZero n] (a : ℂ) (lam : Form0 N n) :
    Continuous fun V : Config N n ↦ D0L a V lam := by
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
  have hV : Continuous fun V : Config N n ↦ V μ x :=
    (continuous_apply x).comp (continuous_apply μ)
  change Continuous fun V : Config N n ↦
    a⁻¹ • (((V μ x : GLN) : Mat) * lam (x + unit n μ) * (((V μ x)⁻¹ : GLN) : Mat) - lam x)
  exact ((((Units.continuous_val.comp hV).mul continuous_const).mul
    (Units.continuous_coe_inv.comp hV)).sub continuous_const).const_smul a⁻¹

end SequenceOperators

namespace WilsonLoop

open SequenceOperators GaugeGroup MultiscaleAverages

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The compressed covariant derivative is continuous in the configuration**: along a family of
configurations `V i → V₀`, `proj ∘ D_{V i} ∘ val → proj ∘ D_{V₀} ∘ val` pointwise. -/
theorem tendsto_compressForm01L2_D0L_apply [NeZero n] {ι : Type*} {l : Filter ι}
    {V : ι → Config N n} {V₀ : Config N n} (hV : Tendsto V l (𝓝 V₀)) (a : ℂ)
    (f : LieSpace.L2 hG (Site n)) :
    Tendsto (fun i ↦ LieSpace.compressForm01L2 hG ((D0L a (V i)).restrictScalars ℝ) f) l
      (𝓝 (LieSpace.compressForm01L2 hG ((D0L a V₀).restrictScalars ℝ) f)) :=
  ((LieSpace.projForm1L2 hG n).continuous_of_finiteDimensional.tendsto _).comp
    (((continuous_D0L_apply a _).tendsto V₀).comp hV)

/-- **The kernel of the forward difference on the `𝔤`-valued `0`-forms consists of translation
invariant forms** (Supplement `S-sec:symbols`, "Cosets": at `U = 1` the kernel of `D` consists of
the constants): if the compression of `D_1` at a real spacing `a ≠ 0` kills `f`, then
`f(x + e_μ) = f(x)` for all `μ` and `x`, so `f` is fixed by every translation
(`periodic_of_periodic_unit`), in particular by those through any `φ : H →+ Site n`. -/
theorem ker_compressForm01L2_D0L_one_le_invariants [NeZero n] {a : ℝ} (ha : a ≠ 0)
    {H : Type*} [AddCommGroup H] (φ : H →+ Site n) :
    LinearMap.ker (LieSpace.compressForm01L2 hG ((D0L (a : ℂ) (1 : Config N n)).restrictScalars ℝ))
      ≤ (siteTranslationRep φ hG).invariants := by
  intro f hf
  rw [LinearMap.mem_ker] at hf
  set lam := LieSpace.valL2 hG (Site n) f
  have hmem : ∀ μ x, D0L (a : ℂ) (1 : Config N n) lam μ x ∈ G.lie := fun μ x ↦
    MultiscaleAverages.D0L_mem_lie hG (fun _ _ ↦ G.carrier.one_mem) a
      (LieSpace.valL2_apply_mem f) μ x
  have h0 : D0L (a : ℂ) (1 : Config N n) lam = 0 := by
    rw [← LieSpace.valForm1L2_projForm1L2_of_mem (hG := hG) hmem]
    exact (congrArg (LieSpace.valForm1L2 hG n) hf).trans (map_zero _)
  have hper : ∀ μ, Function.Periodic lam (unit n μ) := fun μ x ↦ by
    have e := congrFun (congrFun h0 μ) x
    simp only [D0L, LinearMap.coe_mk, AddHom.coe_mk, D0, Dfw, Pi.one_apply, Ad_one, Pi.zero_apply,
      smul_eq_zero, inv_eq_zero, Complex.ofReal_eq_zero, ha, false_or, sub_eq_zero] at e
    exact e
  refine (Representation.mem_invariants _ _).2 fun g ↦ WithLp.ofLp_injective 2 <| funext fun x ↦ ?_
  rw [ofLp_siteTranslationRep_apply, add_comm]
  exact LieSpace.val_injective (periodic_of_periodic_unit hper _ x)

/-- **The compressed step is continuous in the configuration** (Core `prop:relative-average`):
along a family of configurations `V i → V₀` of the level `j < k`, with `V₀` regular at its step,
`proj ∘ c Q(V i) ∘ val → proj ∘ c Q(V₀) ∘ val` pointwise, for every scalar `c`
(`MultiscaleAverages.continuousAt_Qstep_apply`). -/
theorem tendsto_compressForm1L2_Qstep_apply {h m k j : ℕ} (hj : j < k) {inN : GLN → Prop}
    {ι : Type*} {l : Filter ι} {V : ι → Config N (nn h m k j)} {V₀ : Config N (nn h m k j)}
    (hV : Tendsto V l (𝓝 V₀)) (hV₀ : IsRegularStep G inN h j V₀) (c : ℂ)
    (f : LieSpace.L2 hG (Fin 4 × Site (nn h m k j))) :
    Tendsto (fun i ↦ LieSpace.compressForm1L2 hG ((c • Qstep h m k j (V i)).restrictScalars ℝ) f)
      l (𝓝 (LieSpace.compressForm1L2 hG ((c • Qstep h m k j V₀).restrictScalars ℝ) f)) :=
  ((LieSpace.projForm1L2 hG _).continuous_of_finiteDimensional.tendsto _).comp
    ((((continuousAt_Qstep_apply hj hV₀ _).const_smul c).tendsto).comp hV)

/-- **The step at the trivial configuration is onto** (implicit in Core
`prop:momentum-space`(iv), which minimises over the forms `A` with `Q_k A = B` for every `B`; by
`prop:momentum-space`(i) and `prop:relative-average`(v), at `V = 1` the linear part `Q(1)` of the
relative average is the straight average, `(Q(1)A)_μ(y)` the mean over `x ∈ B(y)` of the mean of
`A_μ` over the `L` bonds of the straight path from `x` to `x + L e_μ`): for `j < k`, the
compression of `L² Q(1)` to the `𝔤`-valued `1`-forms of `T^{(j)}` and `T^{(j+1)}` is onto.

A right inverse puts a `1`-form `C` of `T^{(j+1)}` on the middle faces of the blocks:
`A_μ(L y + x_⊥ + h e_μ) = C_μ(y) / L` for the transverse offsets `x_⊥ ∈ [-h, h]³`, and `A = 0`
elsewhere.  Each straight path from a point of `B(L y)` crosses exactly one of these face bonds,
that of its transverse offset, and no path from a neighbouring block meets them; the lattice
`T^{(j)}` has `nn j = L · nn (j + 1)` points per side, so the blocks tile the torus.  Hence
`(L² Q(1) A)_μ(y) = L² · L⁻⁴ Σ_{x_⊥, x_μ} L⁻¹ C_μ(y) / L = C_μ(y)`. -/
theorem surjective_compressForm1L2_Qstep_one {h m k j : ℕ} (hj : j < k) :
    Function.Surjective (LieSpace.compressForm1L2 hG
      (((((2 * h + 1 : ℕ) : ℂ) ^ 2) • Qstep h m k j (1 : Config N (nn h m k j))).restrictScalars
        ℝ)) := by
  sorry

end WilsonLoop

end CoreLean

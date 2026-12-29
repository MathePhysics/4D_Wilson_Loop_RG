module

public import CoreLean.WilsonLoop.Core.RegularGaugeParameter
public import CoreLean.WilsonLoop.Core.StepOperatorsTransport
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.AverageMap

/-!
# Off the invariant vectors, the regular gauge parameter gives the operators of the step

Supplement `S-sec:symbols`, "Cosets".  Let a finite group `K` act on a pair `d` by transports
`(e₀ k, ρ₁ k, e_𝐁 k, e_L k)` of the pair to itself (`PairConcrete.Data.Transport`), with `ρ₁` a
representation on the `1`-forms, which intertwine its Hessian and fix a current `c`: on the torus,
the translations `T_p` which fix a configuration and a current.  The operators of the step then
commute with the action, so that they preserve the `1`-forms of zero average
(`LinearMap.ker ρ₁.averageMap`) and the `0`-forms `λ` and functions `μ` on the bonds of the layers
with `∑_k e₀ k λ = 0`, `∑_k e_L k μ = 0` (`sumKer`), in which the Bloch blocks of the cosets
`𝒪 ≠ ℤp` lie.  Where `Σ` vanishes on these `0`-forms (as it does for translations), the regular
gauge parameter `φ̃ = (D^*D + Σ)⁻¹ D^*` is the source's `φ = (D^*D)ᴰ D^*` on the `1`-forms of zero
average (`Data.gaugeParameterReg_apply_eq_gaugeParameter_apply`), and so are the operators built
from them: `h_φ̃ = h_φ` and `K_φ̃(U, c) = K_φ(U, c)` there, although their forms differ off these
vectors, because the forms are invariant and two invariant forms which agree on the kernel of the
averaging map agree as soon as one argument lies in it
(`Representation.bilin_apply_eq_of_eqOn_ker_averageMap`); then `G₁(U, c)⁻¹`, `G₁(U, c)` and
`(Q G₁(U, c) Q^*)ᴰ - 𝖺` agree there, the compressed Drazin inverses being determined on the
invariant subspaces on which the compressed operators built with `φ̃` are injective
(`CompressedInverse.cdrazin_apply_eq_of_eqOn`).

## Main definitions

* `CoreLean.sumKer e`: the vectors `v` with `∑_k e k v = 0`, for a finite family `e` of
  endomorphisms which need not form a representation.

## Main statements

* `CoreLean.map_mem_sumKer`: a map intertwining two families maps `sumKer` into `sumKer`.
* `CoreLean.sumKer_eq_ker_averageMap`: for a representation, `sumKer` is the kernel of the
  averaging map.
* `CoreLean.PairConcrete.symOp_apply_eq_of_forall`: the symmetric operators of two forms agree at
  a vector at which the forms agree with every vector, on both sides.
* `CoreLean.PairConcrete.Data.Transport.gaugeParameterReg_map`: `φ̃` is intertwined by a transport
  which intertwines `Σ`.
* `CoreLean.PairConcrete.Data.stepG1With_gaugeParameterReg_apply_eq`,
  `Data.blockOperatorOf_stepG1With_gaugeParameterReg_apply_eq`: **off the invariant vectors,
  `G₁(U, c)` and `(Q G₁(U, c) Q^*)ᴰ - 𝖺` built with `φ̃` are those of the step.**

## Implementation notes

Only the action on the `1`-forms is used as a group action (an invariant form pairs an invariant
vector with a vector of zero average to `0`); the `0`-forms, the functions on the bonds of the
layers and on the determining set are transported by families `e₀`, `e_L`, `e_𝐁` with no
composition law, which is more general and fits upstream's permutations of the bonds along the
translations (`lbEquiv`, `bpEquiv`), which are not known to compose.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-prop:current-terms`(b), `S-eq:g-one-inverse`.
-/

@[expose] public section

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The vectors whose sum over a finite family vanishes -/

section SumKer

variable {K R V W : Type*} [Fintype K]

section Semiring

variable [Semiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- **The vectors whose sum over a finite family `e` of endomorphisms vanishes**,
`{v | ∑_k e k v = 0}`.  For the translations `T_p = ker ψ₀` of a torus, the Bloch blocks of the
cosets `𝒪 ≠ ℤp` lie in it (Supplement `S-sec:symbols`, "Cosets"). -/
def sumKer (e : K → V →ₗ[R] V) : Submodule R V :=
  LinearMap.ker (∑ k, e k)

theorem mem_sumKer {e : K → V →ₗ[R] V} {v : V} : v ∈ sumKer e ↔ ∑ k, e k v = 0 := by
  rw [sumKer, LinearMap.mem_ker, LinearMap.sum_apply]

/-- **A map which intertwines two families maps the vectors of zero sum to vectors of zero sum.** -/
theorem map_mem_sumKer {e : K → V →ₗ[R] V} {e' : K → W →ₗ[R] W} {f : V →ₗ[R] W}
    (hf : ∀ k v, f (e k v) = e' k (f v)) {v : V} (hv : v ∈ sumKer e) : f v ∈ sumKer e' := by
  rw [mem_sumKer] at hv ⊢
  simp_rw [← hf, ← map_sum, hv, map_zero]

end Semiring

/-- **For a representation, the vectors of zero sum are the kernel of the averaging map**
(`Representation.mem_ker_averageMap_iff`). -/
theorem sumKer_eq_ker_averageMap [CommRing R] [AddCommGroup V] [Module R V] [Group K]
    [Invertible (Fintype.card K : R)] (ρ : Representation R K V) :
    sumKer (fun k ↦ ρ k) = LinearMap.ker ρ.averageMap := by
  ext v
  rw [mem_sumKer, ρ.mem_ker_averageMap_iff]

end SumKer

/-! ### Symmetric operators -/

namespace PairConcrete

/-- **The symmetric operators of two forms agree at a vector at which the forms agree with every
vector**, on both sides (`symOp_spec`). -/
theorem symOp_apply_eq_of_forall {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {BE : BilinForm ℂ E} (hE : BE.Nondegenerate) {β β' : BilinForm ℂ E} {w : E}
    (h : ∀ u, β w u = β' w u) (h' : ∀ u, β u w = β' u w) :
    symOp BE hE β w = symOp BE hE β' w := by
  refine sub_eq_zero.1 (hE.1 _ fun u ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, symOp_spec, symOp_spec, h, h', sub_self]

end PairConcrete

/-! ### The operators built with `φ̃` off the invariant vectors -/

namespace PairConcrete

namespace Data

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages SequenceOperators
  CompressedInverse CriticalSequence

variable {S : SeqDom} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

/-- **`φ̃ = (D^*D + Σ)⁻¹ D^*` is intertwined by a transport which intertwines `Σ`**:
`φ̃(d') e₁ = e₀ φ̃(d)` (as `Transport.gaugeParameter_map`, with upstream's compressed inverse,
`CompressedInverse.cinv_conj`).  The translations intertwine `Σ` (`sumConst_translateForm0`). -/
theorem Transport.gaugeParameterReg_map {d d' : Data S N} {e₀ : F0 ≃ₗ[ℂ] F0} {e₁ : F1 ≃ₗ[ℂ] F1}
    {eB : (BPt S → Mat) ≃ₗ[ℂ] (BPt S → Mat)} {eL : (LBond S → Mat) ≃ₗ[ℂ] (LBond S → Mat)}
    (ht : d.Transport hG d' e₀ e₁ eB eL) (hsum : ∀ l, sumConst (e₀ l) = e₀ (sumConst l))
    (A : F1) : d'.gaugeParameterReg hG (e₁ A) = e₀ (d.gaugeParameterReg hG A) := by
  have hDD : Ds1L (aC S) d'.U ∘ₗ D0L (aC S) d'.U + sumConst =
      e₀.conj (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U + sumConst) :=
    (e₀.eq_conj_iff).2 fun l ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, ht.D0L_map, ht.Ds1L_map, hsum,
        map_add]
  rw [gaugeParameterReg, gaugeParameterReg, LinearMap.comp_apply, LinearMap.comp_apply,
    ht.Ds1L_map, hDD, (e₀.eq_conj_iff).2 ht.piF0_map, cinv_conj, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]

/-! #### A finite group of transports of a pair to itself -/

variable {d : Data S N} {K : Type*} [Group K] [Fintype K]
  {e₀ : K → Form0 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
  {ρ₁ : Representation ℂ K (Form1 N (SequenceAverages.N0 S))}
  {eB : K → (BPt S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (BPt S → Matrix (Fin N) (Fin N) ℂ)}
  {eL : K → (LBond S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
  (ht : ∀ k, d.Transport hG d (e₀ k) (ρ₁.toLinearEquiv k) (eB k) (eL k))
  (hhess : ∀ k A, hessLin (aC S) hG (aC_ne S) d.U (ρ₁ k A) =
    ρ₁ k (hessLin (aC S) hG (aC_ne S) d.U A))
  (hsum : ∀ k l, sumConst (e₀ k l) = e₀ k (sumConst l))
  (hsum0 : ∀ l ∈ sumKer (R := ℂ) fun k ↦
    (e₀ k : Form0 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)),
    sumConst l = 0) [Invertible (Fintype.card K : ℂ)]
  (hK0 : IsUnit (ckern (piF0 hG d.ΩD) (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U + sumConst)))
  {c : Form1 N (SequenceAverages.N0 S)} (hc : ∀ k, ρ₁ k c = c)

include ht hsum0 hK0 in
/-- **On the `1`-forms of zero average, `φ̃ = φ`**: `D^*` maps them to `0`-forms of zero sum
(`map_mem_sumKer`, through `sumKer_eq_ker_averageMap`), on which `Σ` vanishes
(`gaugeParameterReg_apply_eq_gaugeParameter_apply`). -/
theorem gaugeParameterReg_apply_eq_of_mem_ker_averageMap {A : F1}
    (hA : A ∈ LinearMap.ker ρ₁.averageMap) :
    d.gaugeParameterReg hG A = d.gaugeParameter hG A :=
  gaugeParameterReg_apply_eq_gaugeParameter_apply
    (W := sumKer (R := ℂ) fun k ↦ (e₀ k : F0 →ₗ[ℂ] F0))
    (fun _ hl ↦ map_mem_sumKer (fun k l ↦ (ht k).piF0_map l) hl)
    (fun _ hl ↦ map_mem_sumKer (f := Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U)
      (fun k l ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, (ht k).D0L_map,
        (ht k).Ds1L_map]) hl)
    hsum0 hK0 (map_mem_sumKer (e := fun k ↦ ρ₁ k) (fun k A ↦ (ht k).Ds1L_map A)
      ((sumKer_eq_ker_averageMap ρ₁).ge hA))

include ht hhess hsum hsum0 hK0 hc in
/-- **On the `1`-forms of zero average, `G₁(U, c)⁻¹` built with `φ̃` is that of the step**:
`h_φ̃ = h_φ` and `K_φ̃(U, c) = K_φ(U, c)` there.  Their forms agree on pairs of forms of zero
average (`gaugeParameterReg_apply_eq_of_mem_ker_averageMap`), and are invariant
(`Transport.gaugeInvariantHessianFormWith_map`, `Transport.hessianDifferenceFormWith_map`), so
that they agree as soon as one of the two forms has zero average
(`Representation.bilin_apply_eq_of_eqOn_ker_averageMap`). -/
theorem stepG1InvWith_gaugeParameterReg_apply_eq {A : F1}
    (hA : A ∈ LinearMap.ker ρ₁.averageMap) :
    d.stepG1InvWith hG (d.gaugeParameterReg hG) c A = d.stepG1Inv hG c A := by
  have hφ := fun {A} (hA : A ∈ LinearMap.ker ρ₁.averageMap) ↦
    gaugeParameterReg_apply_eq_of_mem_ker_averageMap ht hsum0 hK0 hA
  have hreg : ∀ k A, d.gaugeParameterReg hG (ρ₁ k A) = e₀ k (d.gaugeParameterReg hG A) :=
    fun k ↦ (ht k).gaugeParameterReg_map (hsum k)
  have hpar : ∀ k A, d.gaugeParameter hG (ρ₁ k A) = e₀ k (d.gaugeParameter hG A) :=
    fun k ↦ (ht k).gaugeParameter_map
  -- the gauge invariant part of the Hessian
  have hh : d.gaugeInvariantHessianWith hG (d.gaugeParameterReg hG) A =
      d.gaugeInvariantHessianWith hG (d.gaugeParameter hG) A := by
    have hinv (φ : F1 →ₗ[ℂ] F0) (hφk : ∀ k A, φ (ρ₁ k A) = e₀ k (φ A)) (k : K) (u v : F1) :
        d.gaugeInvariantHessianFormWith hG φ (ρ₁ k u) (ρ₁ k v) =
          d.gaugeInvariantHessianFormWith hG φ u v :=
      (ht k).gaugeInvariantHessianFormWith_map (hφk k) (hhess k) u v
    have heq : ∀ u ∈ LinearMap.ker ρ₁.averageMap, ∀ w ∈ LinearMap.ker ρ₁.averageMap,
        d.gaugeInvariantHessianFormWith hG (d.gaugeParameterReg hG) u w =
          d.gaugeInvariantHessianFormWith hG (d.gaugeParameter hG) u w := fun u hu w hw ↦ by
      rw [gaugeInvariantHessianFormWith_apply, gaugeInvariantHessianFormWith_apply, hφ hu, hφ hw]
    exact symOp_apply_eq_of_forall _
      (ρ₁.bilin_apply_eq_of_eqOn_ker_averageMap' (hinv _ hreg) (hinv _ hpar) heq hA)
      (ρ₁.bilin_apply_eq_of_eqOn_ker_averageMap (hinv _ hreg) (hinv _ hpar) heq · hA)
  -- the Hessian difference
  have hK : d.hessianDifferenceWith (d.gaugeParameterReg hG) c A =
      d.hessianDifferenceWith (d.gaugeParameter hG) c A := by
    have hinv (φ : F1 →ₗ[ℂ] F0) (hφk : ∀ k A, φ (ρ₁ k A) = e₀ k (φ A)) (k : K) (u v : F1) :
        WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ (d.hessianDefectForm c) (ρ₁ k u)
          (ρ₁ k v) =
          WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ (d.hessianDefectForm c) u v := by
      have := (ht k).hessianDifferenceFormWith_map (hφk k) c u v
      rwa [Representation.toLinearEquiv_apply, hc] at this
    have heq : ∀ u ∈ LinearMap.ker ρ₁.averageMap, ∀ w ∈ LinearMap.ker ρ₁.averageMap,
        WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameterReg hG)
            (d.hessianDefectForm c) u w =
          WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG)
            (d.hessianDefectForm c) u w := fun u hu w hw ↦ by
      rw [WilsonLoop.hessianDifferenceForm_apply, WilsonLoop.hessianDifferenceForm_apply, hφ hu,
        hφ hw]
    simp only [hessianDifferenceWith, LinearMap.comp_apply, symOpLinear_apply]
    exact symOp_apply_eq_of_forall _
      (ρ₁.bilin_apply_eq_of_eqOn_ker_averageMap' (hinv _ hreg) (hinv _ hpar) heq hA)
      (ρ₁.bilin_apply_eq_of_eqOn_ker_averageMap (hinv _ hreg) (hinv _ hpar) heq · hA)
  simp only [← stepG1InvWith_gaugeParameter, stepG1InvWith, stepDefectWith, LinearMap.add_apply,
    LinearMap.sub_apply, hh, hK]

omit [Fintype K] [Invertible (Fintype.card K : ℂ)] in
include ht hhess hc in
/-- **`G₁(U, c)⁻¹` built with an intertwined gauge parameter commutes with the action**, at a
fixed current (`Transport.stepG1InvWith_map`). -/
theorem stepG1InvWith_map_of_fixed {φ : F1 →ₗ[ℂ] F0} (hφk : ∀ k A, φ (ρ₁ k A) = e₀ k (φ A))
    (k : K) (A : F1) :
    d.stepG1InvWith hG φ c (ρ₁ k A) = ρ₁ k (d.stepG1InvWith hG φ c A) := by
  have := (ht k).stepG1InvWith_map (hφk k) (hhess k) c A
  simp only [Representation.toLinearEquiv_apply, hc] at this
  -- `exact` unfolds the two module structures of the `1`-forms (maximum recursion)
  convert this using 2

omit [Fintype K] [Invertible (Fintype.card K : ℂ)] in
include ht hhess hc in
/-- **`G₁(U, c)` built with an intertwined gauge parameter commutes with the action**, at a fixed
current (`Transport.stepG1With_eq`). -/
theorem stepG1With_map_of_fixed {φ : F1 →ₗ[ℂ] F0} (hφk : ∀ k A, φ (ρ₁ k A) = e₀ k (φ A))
    (k : K) (A : F1) :
    d.stepG1With hG φ c (ρ₁ k A) = ρ₁ k (d.stepG1With hG φ c A) := by
  have h := LinearMap.congr_fun ((ht k).stepG1With_eq (hφk k) (hhess k) c)
    (ρ₁.toLinearEquiv k A)
  rwa [Representation.toLinearEquiv_apply ρ₁ k c, hc, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply] at h

include ht hhess hsum hsum0 hK0 hc in
/-- **On the `1`-forms of zero average, `G₁(U, c)` built with `φ̃` is that of the step**, where
the compressed `G₁(U, c)⁻¹` built with `φ̃` is invertible: both compressed Drazin inverses are
determined on the invariant subspace of the forms of zero average, on which the two operators
agree (`stepG1InvWith_gaugeParameterReg_apply_eq`, `CompressedInverse.cdrazin_apply_eq_of_eqOn`). -/
theorem stepG1With_gaugeParameterReg_apply_eq
    (hK1 : IsUnit (ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG (d.gaugeParameterReg hG) c)))
    {A : F1} (hA : A ∈ LinearMap.ker ρ₁.averageMap) :
    d.stepG1With hG (d.gaugeParameterReg hG) c A = d.stepG1 hG c A := by
  rw [← stepG1With_gaugeParameter, stepG1With, stepG1With]
  have hreg := stepG1InvWith_map_of_fixed ht hhess hc (φ := d.gaugeParameterReg hG)
    fun k ↦ (ht k).gaugeParameterReg_map (hsum k)
  have hpar := stepG1InvWith_map_of_fixed ht hhess hc (φ := d.gaugeParameter hG)
    fun k ↦ (ht k).gaugeParameter_map
  -- `⟨hreg⟩` unfolds the two module structures of the `1`-forms (maximum recursion);
  -- `constructor` does not
  have hreg' : ρ₁.IsIntertwiningMap ρ₁ (d.stepG1InvWith hG (d.gaugeParameterReg hG) c) := by
    constructor
    exact hreg
  have hpar' : ρ₁.IsIntertwiningMap ρ₁ (d.stepG1InvWith hG (d.gaugeParameter hG) c) := by
    constructor
    exact hpar
  refine cdrazin_apply_eq_of_eqOn (T := d.stepG1InvWith hG (d.gaugeParameterReg hG) c)
    (T' := d.stepG1InvWith hG (d.gaugeParameter hG) c) (piF1_idem hG d.ΩD)
    (fun _ ↦ Representation.IsIntertwiningMap.map_mem_ker_averageMap
      ⟨fun k x ↦ (ht k).piF1_map x⟩)
    (fun _ ↦ hreg'.map_mem_ker_averageMap) (fun _ ↦ hpar'.map_mem_ker_averageMap)
    (fun _ hx _ ↦ ?_) (fun _ _ hx hTx ↦ eq_zero_of_isUnit_ckern hK1 hx hTx) hA
  rw [stepG1InvWith_gaugeParameterReg_apply_eq ht hhess hsum hsum0 hK0 hc hx,
    stepG1InvWith_gaugeParameter]

omit [Invertible (Fintype.card K : ℂ)] in
include ht hhess hsum hsum0 hc in
/-- **On the functions on the bonds of the layers of zero sum, `(Q G₁(U, c) Q^*)ᴰ - 𝖺` built with
`φ̃` is that of the step** (Supplement `S-sec:symbols`, "Cosets"), where the compressed
`D^*D + Σ`, `G₁(U, c)⁻¹` and `Q G₁(U, c) Q^*` built with `φ̃` are invertible
(`Data.RegInvertible`): `Q^*` maps them to `1`-forms of zero average, on which the two
`G₁(U, c)` agree (`stepG1With_gaugeParameterReg_apply_eq`), and the compressed Drazin inverses are
determined there (`CompressedInverse.cdrazin_apply_eq_of_eqOn`). -/
theorem blockOperatorOf_stepG1With_gaugeParameterReg_apply_eq (hR : d.RegInvertible hG c)
    {μ : LBond S → Mat}
    (hμ : μ ∈ sumKer (R := ℂ) fun k ↦ (eL k : (LBond S → Mat) →ₗ[ℂ] (LBond S → Mat))) :
    blockOperatorOf hG S d (d.stepG1With hG (d.gaugeParameterReg hG) c) μ =
      blockOperatorOf hG S d (d.stepG1 hG c) μ := by
  let : Invertible (Fintype.card K : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hQ {φ : F1 →ₗ[ℂ] F0} (hφk : ∀ k A, φ (ρ₁ k A) = e₀ k (φ A)) (k : K)
      (ν : LBond S → Mat) :
      (Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG φ c ∘ₗ QseqStar S d.inN d.log d.U) (eL k ν) =
        eL k ((Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG φ c ∘ₗ QseqStar S d.inN d.log d.U) ν) := by
    simp only [LinearMap.comp_apply, (ht k).QseqStar_map, Representation.toLinearEquiv_apply,
      stepG1With_map_of_fixed ht hhess hc hφk]
    exact (ht k).Qseq_map _
  have hreg := hQ (φ := d.gaugeParameterReg hG) fun k ↦ (ht k).gaugeParameterReg_map (hsum k)
  have hpar := hQ (φ := d.gaugeParameter hG) fun k ↦ (ht k).gaugeParameter_map
  rw [← stepG1With_gaugeParameter, blockOperatorOf, blockOperatorOf, LinearMap.sub_apply,
    LinearMap.sub_apply, sub_left_inj]
  refine cdrazin_apply_eq_of_eqOn
    (T := Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG (d.gaugeParameterReg hG) c ∘ₗ
      QseqStar S d.inN d.log d.U)
    (T' := Qseq S d.inN d.log d.U ∘ₗ d.stepG1With hG (d.gaugeParameter hG) c ∘ₗ
      QseqStar S d.inN d.log d.U) (piFun_idem hG (LBond S))
    (fun _ hx ↦ map_mem_sumKer (fun k x ↦ (ht k).piL_map x) hx)
    (fun _ hx ↦ map_mem_sumKer (fun k x ↦ ?_) hx) (fun _ hx ↦ map_mem_sumKer (fun k x ↦ ?_) hx)
    (fun _ hx _ ↦ ?_)
    (fun _ _ hx hTx ↦ eq_zero_of_isUnit_ckern hR.isUnit_qseq_stepG1With_qseqStar hx hTx) hμ
  · apply hreg
  · apply hpar
  · have hQs : QseqStar S d.inN d.log d.U _ ∈ LinearMap.ker ρ₁.averageMap :=
      sumKer_eq_ker_averageMap ρ₁ ▸
        map_mem_sumKer (e' := fun k ↦ ρ₁ k) (fun k ν ↦ (ht k).QseqStar_map ν) hx
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      stepG1With_gaugeParameterReg_apply_eq ht hhess hsum hsum0 hR.isUnit_lap_add_sumConst hc
        hR.isUnit_stepG1InvWith hQs, stepG1With_gaugeParameter]

end Data

end PairConcrete

end CoreLean

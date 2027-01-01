module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Sums of families which stabilise, and polarisation

A family `t m`, `m → ∞`, of functions of an index stabilises if at each index `t m i` is eventually
constant.

* `hasSum_of_tendsto_sum` identifies the sum of the stable values: finite sums of `t m` converge,
  the stable values are attained on finite sets which exhaust the indices, and the rest of each
  finite sum tends to zero.
* `stableSums` is the linear space of the families which stabilise to a summable function, each
  with its sum.
* `IsBilinearMap.mem_of_mem_span`: a symmetric bilinear map has its values in a submodule if its
  diagonal has. `exists_hasSum_of_mem_span` applies this to `stableSums`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

variable {α ι E : Type*}

/-- **The sum of the stable values.** Let `t m` be equal to `H` on finite sets `B m` which exhaust
the indices, with bounded sums of norms there. If the sums of `t m` over finite sets `L m ⊇ B m`
tend to `a` and the parts of these sums off `B m` tend to zero, then `H` has the sum `a`. -/
theorem hasSum_of_tendsto_sum [NormedAddCommGroup E] [CompleteSpace E] [DecidableEq ι]
    {l : Filter α} [l.NeBot] {t : α → ι → E} {H : ι → E} {B L : α → Finset ι} {a : E} {K : ℝ}
    (hB : Tendsto B l atTop) (hBL : ∀ᶠ m in l, B m ⊆ L m)
    (hH : ∀ᶠ m in l, ∀ i ∈ B m, t m i = H i) (hK : ∀ᶠ m in l, ∑ i ∈ B m, ‖t m i‖ ≤ K)
    (htail : Tendsto (fun m ↦ ∑ i ∈ L m \ B m, t m i) l (𝓝 0))
    (hsum : Tendsto (fun m ↦ ∑ i ∈ L m, t m i) l (𝓝 a)) : HasSum H a := by
  have hs : Summable H := by
    refine .of_norm (summable_of_sum_le (c := K) (fun _ ↦ norm_nonneg _) fun s ↦ ?_)
    obtain ⟨m, hs, hm, hk⟩ := ((hB.eventually_ge_atTop s).and (hH.and hK)).exists
    refine (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ norm_nonneg _).trans ?_
    exact (sum_congr rfl fun i hi ↦ by rw [hm i hi]).trans_le hk
  have h : Tendsto (fun m ↦ ∑ i ∈ B m, H i) l (𝓝 a) := by
    have := hsum.sub htail
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hBL, hH] with m hm hm'
    rw [← sum_sdiff hm, add_sub_cancel_left]
    exact sum_congr rfl hm'
  exact tendsto_nhds_unique (hs.hasSum.comp hB) h ▸ hs.hasSum

section

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (ι E 𝕜) in
/-- The families `t` which stabilise along `l` to a function with a sum, paired with this sum. -/
def stableSums (l : Filter α) : Submodule 𝕜 ((α → ι → E) × E) where
  carrier := {p | ∃ H : ι → E, (∀ i, ∀ᶠ m in l, p.1 m i = H i) ∧ HasSum H p.2}
  zero_mem' := ⟨0, fun _ ↦ .of_forall fun _ ↦ rfl, hasSum_zero⟩
  add_mem' := by
    rintro _ _ ⟨H, h, hs⟩ ⟨H', h', hs'⟩
    exact ⟨H + H', fun i ↦ by filter_upwards [h i, h' i] with m e e' using congrArg₂ _ e e',
      hs.add hs'⟩
  smul_mem' := by
    rintro c _ ⟨H, h, hs⟩
    exact ⟨c • H, fun i ↦ (h i).mono fun m e ↦ congrArg (c • ·) e, hs.const_smul c⟩

@[simp]
theorem mem_stableSums {l : Filter α} {p : (α → ι → E) × E} :
    p ∈ stableSums ι E 𝕜 l ↔
      ∃ H : ι → E, (∀ i, ∀ᶠ m in l, p.1 m i = H i) ∧ HasSum H p.2 :=
  Iff.rfl

end

/-- **Polarisation over a span.** If a symmetric bilinear map takes its diagonal values on an
additive submonoid `W` in a submodule `S`, it takes all its values on the span of `W` in `S`. -/
theorem IsBilinearMap.mem_of_mem_span {R V X : Type*} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup V] [Module R V] [AddCommGroup X] [Module R X] {q : V → V → X}
    (hq : IsBilinearMap R q) (hsymm : ∀ v w, q v w = q w v) {W : AddSubmonoid V}
    {S : Submodule R X} (h : ∀ v ∈ W, q v v ∈ S) {v w : V}
    (hv : v ∈ Submodule.span R (W : Set V)) (hw : w ∈ Submodule.span R (W : Set V)) :
    q v w ∈ S := by
  have hW : ∀ v ∈ W, ∀ w ∈ W, hq.toLinearMap v w ∈ S := by
    intro v hv w hw
    have e : q v w = (⅟2 : R) • (q (v + w) (v + w) - q v v - q w w) := by
      rw [hq.add_left, hq.add_right, hq.add_right, hsymm w v,
        show q v v + q v w + (q v w + q w w) - q v v - q w w = (2 : R) • q v w by
          rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]
    change q v w ∈ S
    rw [e]
    exact S.smul_mem _ (S.sub_mem (S.sub_mem (h _ (W.add_mem hv hw)) (h _ hv)) (h _ hw))
  have hl : ∀ v ∈ W, ∀ w ∈ Submodule.span R (W : Set V), hq.toLinearMap v w ∈ S := fun v hv ↦
    Submodule.span_le (p := S.comap (hq.toLinearMap v)).2 (hW v hv)
  exact Submodule.span_le (p := S.comap (hq.toLinearMap.flip w)).2 (fun v hv ↦ hl v hv w hw) hv

/-- **Polarisation of a sum of stable values.** Let `t m i` and `A` be symmetric bilinear maps. If
on the diagonal of `W` the values `t m i v v` stabilise to a function of `i` with the sum `A v v`,
then the same holds for all pairs in the span of `W`. -/
theorem exists_hasSum_of_mem_span {𝕜 V : Type*} [NormedField 𝕜] [Invertible (2 : 𝕜)]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [AddCommGroup V] [Module 𝕜 V] {l : Filter α}
    {t : α → ι → V → V → E} {A : V → V → E} (ht : ∀ m i, IsBilinearMap 𝕜 (t m i))
    (hA : IsBilinearMap 𝕜 A) (ht' : ∀ m i v w, t m i v w = t m i w v)
    (hA' : ∀ v w, A v w = A w v) {W : AddSubmonoid V}
    (h : ∀ v ∈ W, ∃ H : ι → E, (∀ i, ∀ᶠ m in l, t m i v v = H i) ∧ HasSum H (A v v)) {v w : V}
    (hv : v ∈ Submodule.span 𝕜 (W : Set V)) (hw : w ∈ Submodule.span 𝕜 (W : Set V)) :
    ∃ H : ι → E, (∀ i, ∀ᶠ m in l, t m i v w = H i) ∧ HasSum H (A v w) := by
  have hq : IsBilinearMap 𝕜 fun v w ↦ ((fun m i ↦ t m i v w, A v w) : (α → ι → E) × E) :=
    ⟨fun _ _ _ ↦ Prod.ext (funext₂ fun m i ↦ (ht m i).add_left _ _ _) (hA.add_left _ _ _),
      fun _ _ _ ↦ Prod.ext (funext₂ fun m i ↦ (ht m i).smul_left _ _ _) (hA.smul_left _ _ _),
      fun _ _ _ ↦ Prod.ext (funext₂ fun m i ↦ (ht m i).add_right _ _ _) (hA.add_right _ _ _),
      fun _ _ _ ↦ Prod.ext (funext₂ fun m i ↦ (ht m i).smul_right _ _ _) (hA.smul_right _ _ _)⟩
  exact mem_stableSums.1 (hq.mem_of_mem_span (S := stableSums ι E 𝕜 l)
    (fun _ _ ↦ Prod.ext (funext₂ fun _ _ ↦ ht' _ _ _ _) (hA' _ _))
    (fun v hv ↦ mem_stableSums.2 (h v hv)) hv hw)

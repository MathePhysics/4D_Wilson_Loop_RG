module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Bounds on the iterated derivatives of a family of maps along a filter

A family of maps `f a : E → F`, indexed by `a : α`, has *jet bounds* of order `n` at the points
`x a`, with the weight `u a` and the cost `κ a` of a derivative, along a filter `l` on `α`
(`IsBigOJet 𝕜 n l f x u κ`), if eventually along `l` the map `f a` is `C^n` at `x a` and its
derivatives of order `j ≤ n` there are `O(u a * κ a ^ j)`.

This is the form of the bounds of the symbols of pseudo-differential calculus, "a derivative costs
one factor `κ`": for the symbols of lattice operators near a singular momentum `ℓ ≡ 0`, with
`κ = |ℓ|⁻¹`, the weight `u` is the size of the symbol and each derivative in the momenta costs one
factor `|ℓ|⁻¹`.  The bounds are closed under sums, continuous linear maps and bounded bilinear maps,
the weights multiplying (Leibniz's rule); in particular under the composition of operators and the
traces.

## Main definitions

* `IsBigOJet 𝕜 n l f x u κ`: `f a` is eventually `C^n` at `x a` along `l`, and
  `D^j (f a) (x a) = O(u a * κ a ^ j)` for `j ≤ n`.

## Main statements

* `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt`: Leibniz's bound
  `‖D^n B(f, g)(x)‖ ≤ ‖B‖ Σ_i (n choose i) ‖D^i f(x)‖ ‖D^{n-i} g(x)‖` for maps which are only `C^n`
  at `x`, the local form of Mathlib's `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear`.
* `IsBigOJet.const`, `IsBigOJet.mono`, `IsBigOJet.trans_isBigO`, `IsBigOJet.trans_isBigO_cost`:
  constant families, smaller filters, larger weights and costs.
* `IsBigOJet.add`, `IsBigOJet.sub`, `IsBigOJet.neg`, `IsBigOJet.sum`: sums keep the weight.
* `IsBigOJet.clm_comp`: a continuous linear map keeps the weight.
* `IsBigOJet.bilinear`: a bounded bilinear map multiplies the weights; `IsBigOJet.smul_const`,
  `IsBigOJet.const_smul`.
* `IsBigOJet.exists_norm_iteratedFDeriv_le`: along a principal filter, the bounds hold with one
  constant on the whole set.

## References

* Supplement `S-prop:bare-polarisation`, Step 3: "a derivative in `ξ` costs at most one factor
  `a⁻¹`".
-/

@[expose] public section

open Filter Asymptotics Set
open scoped Topology

variable {𝕜 α E F G H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- **Leibniz's bound at a point**: for `f`, `g` of class `C^n` at `x` and `B` bilinear,
`‖D^n B(f, g)(x)‖ ≤ ‖B‖ Σ_{i ≤ n} (n choose i) ‖D^i f(x)‖ ‖D^{n-i} g(x)‖`.  The maps are `C^n` on
an open neighbourhood of `x`, where the iterated derivatives are those within it
(`ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear`). -/
theorem ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt
    (B : F →L[𝕜] G →L[𝕜] H) {f : E → F} {g : E → G} {x : E} {n : ℕ}
    (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g x) :
    ‖iteratedFDeriv 𝕜 n (fun y ↦ B (f y) (g y)) x‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv 𝕜 i f x‖ *
        ‖iteratedFDeriv 𝕜 (n - i) g x‖ := by
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1
    ((hf.eventually (by simp)).and (hg.eventually (by simp)))
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (fun y hy ↦ (hts hy).1.contDiffWithinAt) (fun y hy ↦ (hts hy).2.contDiffWithinAt)
    ht.uniqueDiffOn hxt le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ ht hxt] using h

/-- **Jet bounds along a filter**: eventually along `l`, the map `f a` is `C^n` at `x a` and its
derivatives of order `j ≤ n` there are `O(u a * κ a ^ j)`: each derivative costs one factor
`κ a`. -/
structure IsBigOJet (𝕜 : Type*) [NontriviallyNormedField 𝕜] {α E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (n : ℕ)
    (l : Filter α) (f : α → E → F) (x : α → E) (u κ : α → ℝ) : Prop where
  /-- Eventually, `f a` is `C^n` at `x a`. -/
  eventually_contDiffAt : ∀ᶠ a in l, ContDiffAt 𝕜 n (f a) (x a)
  /-- The derivative of order `j ≤ n` is `O(u * κ ^ j)`. -/
  isBigO : ∀ j ≤ n, (fun a ↦ iteratedFDeriv 𝕜 j (f a) (x a)) =O[l] fun a ↦ u a * κ a ^ j

namespace IsBigOJet

variable {n m : ℕ} {l : Filter α} {f f' : α → E → F} {x : α → E} {u v κ κ' : α → ℝ}

/-- The value is `O(u)`. -/
theorem isBigO_apply (h : IsBigOJet 𝕜 n l f x u κ) : (fun a ↦ f a (x a)) =O[l] u := by
  simpa using (isBigO_norm_left.2 (h.isBigO 0 (Nat.zero_le n))).congr_left
    fun a ↦ norm_iteratedFDeriv_zero

/-- Jet bounds of a lower order. -/
theorem of_le (h : IsBigOJet 𝕜 n l f x u κ) (hm : m ≤ n) : IsBigOJet 𝕜 m l f x u κ :=
  ⟨h.eventually_contDiffAt.mono fun _ ha ↦ ha.of_le (by exact_mod_cast hm),
    fun j hj ↦ h.isBigO j (hj.trans hm)⟩

/-- A larger weight. -/
theorem trans_isBigO (h : IsBigOJet 𝕜 n l f x u κ) (huv : u =O[l] v) : IsBigOJet 𝕜 n l f x v κ :=
  ⟨h.eventually_contDiffAt, fun j hj ↦ (h.isBigO j hj).trans (huv.mul (isBigO_refl _ l))⟩

/-- A larger cost of a derivative. -/
theorem trans_isBigO_cost (h : IsBigOJet 𝕜 n l f x u κ) (hκ : κ =O[l] κ') :
    IsBigOJet 𝕜 n l f x u κ' :=
  ⟨h.eventually_contDiffAt, fun j hj ↦ (h.isBigO j hj).trans
    ((isBigO_refl u l).mul (hκ.pow j))⟩

/-- Jet bounds along a smaller filter. -/
theorem mono {l' : Filter α} (h : IsBigOJet 𝕜 n l f x u κ) (hl : l' ≤ l) :
    IsBigOJet 𝕜 n l' f x u κ :=
  ⟨h.eventually_contDiffAt.filter_mono hl, fun j hj ↦ (h.isBigO j hj).mono hl⟩

/-- Jet bounds pass to the families which agree near the points, eventually. -/
theorem congr (h : IsBigOJet 𝕜 n l f x u κ) (hf : ∀ᶠ a in l, f a =ᶠ[𝓝 (x a)] f' a) :
    IsBigOJet 𝕜 n l f' x u κ := by
  refine ⟨(h.eventually_contDiffAt.and hf).mono fun a ha ↦ ha.1.congr_of_eventuallyEq
    ha.2.symm, fun j hj ↦ (h.isBigO j hj).congr' (hf.mono fun a ha ↦ ?_) EventuallyEq.rfl⟩
  exact (ha.iteratedFDeriv 𝕜 j).eq_of_nhds

variable (𝕜 n l x κ) in
/-- **A constant family** has the jet bounds of every weight `u` bounded below, `1 = O(u)`: its
derivatives of positive order vanish. -/
theorem const (w : F) (hu : (fun _ ↦ (1 : ℝ)) =O[l] u) :
    IsBigOJet 𝕜 n l (fun _ _ ↦ w) x u κ := by
  refine ⟨Eventually.of_forall fun _ ↦ contDiffAt_const, fun j _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [← isBigO_norm_left]
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using
      ((isBigO_const_const w one_ne_zero l).trans hu).norm_left
  · simpa [iteratedFDeriv_const_of_ne hj.ne'] using isBigO_zero _ _

/-- A sum keeps the weight. -/
theorem add (hf : IsBigOJet 𝕜 n l f x u κ) (hf' : IsBigOJet 𝕜 n l f' x u κ) :
    IsBigOJet 𝕜 n l (fun a y ↦ f a y + f' a y) x u κ := by
  refine ⟨(hf.eventually_contDiffAt.and hf'.eventually_contDiffAt).mono fun a ha ↦ ha.1.add ha.2,
    fun j hj ↦ ((hf.isBigO j hj).add (hf'.isBigO j hj)).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hf.eventually_contDiffAt, hf'.eventually_contDiffAt] with a ha ha'
  exact (iteratedFDeriv_add_apply (ha.of_le (by exact_mod_cast hj))
    (ha'.of_le (by exact_mod_cast hj))).symm

/-- The negative keeps the weight. -/
theorem neg (hf : IsBigOJet 𝕜 n l f x u κ) : IsBigOJet 𝕜 n l (fun a y ↦ -f a y) x u κ :=
  ⟨hf.eventually_contDiffAt.mono fun _ ha ↦ ha.neg, fun j hj ↦
    (hf.isBigO j hj).neg_left.congr_left fun _ ↦ (iteratedFDeriv_neg_apply).symm⟩

/-- A difference keeps the weight. -/
theorem sub (hf : IsBigOJet 𝕜 n l f x u κ) (hf' : IsBigOJet 𝕜 n l f' x u κ) :
    IsBigOJet 𝕜 n l (fun a y ↦ f a y - f' a y) x u κ := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

/-- A finite sum keeps the weight. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → α → E → F}
    (h : ∀ i ∈ s, IsBigOJet 𝕜 n l (f i) x u κ) :
    IsBigOJet 𝕜 n l (fun a y ↦ ∑ i ∈ s, f i a y) x u κ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Eventually.of_forall fun _ ↦ by simpa using contDiffAt_const, fun j _ ↦ ?_⟩
    simpa using isBigO_zero _ _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-- **A continuous linear map keeps the weight.** -/
theorem clm_comp (hf : IsBigOJet 𝕜 n l f x u κ) (L : F →L[𝕜] G) :
    IsBigOJet 𝕜 n l (fun a y ↦ L (f a y)) x u κ := by
  refine ⟨hf.eventually_contDiffAt.mono fun _ ha ↦ L.contDiff.contDiffAt.comp _ ha,
    fun j hj ↦ ?_⟩
  refine (IsBigO.of_norm_eventuallyLE ?_).trans ((hf.isBigO j hj).norm_left.const_mul_left ‖L‖)
  filter_upwards [hf.eventually_contDiffAt] with a ha
  rw [show (fun y ↦ L (f a y)) = L ∘ f a from rfl,
    L.iteratedFDeriv_comp_left ha (by exact_mod_cast hj)]
  exact L.norm_compContinuousMultilinearMap_le _

/-- **Leibniz's rule: a bounded bilinear map multiplies the weights.** -/
theorem bilinear {g : α → E → G} (B : F →L[𝕜] G →L[𝕜] H) (hf : IsBigOJet 𝕜 n l f x u κ)
    (hg : IsBigOJet 𝕜 n l g x v κ) :
    IsBigOJet 𝕜 n l (fun a y ↦ B (f a y) (g a y)) x (u * v) κ := by
  refine ⟨(hf.eventually_contDiffAt.and hg.eventually_contDiffAt).mono fun _ ha ↦
    (B.contDiff.contDiffAt.comp _ ha.1).clm_apply ha.2, fun j hj ↦ ?_⟩
  refine (IsBigO.of_norm_eventuallyLE (g := fun a ↦ ‖B‖ * ∑ i ∈ Finset.range (j + 1),
    (j.choose i : ℝ) * ‖iteratedFDeriv 𝕜 i (f a) (x a)‖ * ‖iteratedFDeriv 𝕜 (j - i) (g a) (x a)‖)
    ?_).trans (IsBigO.const_mul_left (IsBigO.fun_sum fun i hi ↦ ?_) ‖B‖)
  · filter_upwards [hf.eventually_contDiffAt, hg.eventually_contDiffAt] with a ha hb
    exact B.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt (ha.of_le (by exact_mod_cast hj))
      (hb.of_le (by exact_mod_cast hj))
  · have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine ((((hf.isBigO i (hij.trans hj)).norm_left.mul
      (hg.isBigO (j - i) ((Nat.sub_le j i).trans hj)).norm_left).const_mul_left
        (j.choose i : ℝ)).congr_left fun a ↦ by ring).trans (isBigO_of_le l fun a ↦ ?_)
    rw [show u a * κ a ^ i * (v a * κ a ^ (j - i)) = (u * v) a * (κ a ^ i * κ a ^ (j - i)) by
      simp only [Pi.mul_apply]; ring, ← pow_add, Nat.add_sub_cancel' hij]

section SMul

variable {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F]
  [IsScalarTower 𝕜 𝕜' F] {g : α → E → 𝕜'}

/-- A family of scalars times a family of vectors: the weights multiply.  The scalars are in a
normed field `𝕜'` over the field `𝕜` of the derivatives. -/
theorem smul (hg : IsBigOJet 𝕜 n l g x v κ) (hf : IsBigOJet 𝕜 n l f x u κ) :
    IsBigOJet 𝕜 n l (fun a y ↦ g a y • f a y) x (v * u) κ :=
  hg.bilinear (ContinuousLinearMap.lsmul 𝕜 𝕜') hf

/-- A family of scalars times a fixed vector keeps the weight. -/
theorem smul_const (hg : IsBigOJet 𝕜 n l g x u κ) (w : F) :
    IsBigOJet 𝕜 n l (fun a y ↦ g a y • w) x u κ :=
  hg.clm_comp ((ContinuousLinearMap.id 𝕜 𝕜').smulRight w)

end SMul

/-- A fixed scalar times a family of vectors keeps the weight. -/
theorem const_smul (hf : IsBigOJet 𝕜 n l f x u κ) (r : 𝕜) :
    IsBigOJet 𝕜 n l (fun a y ↦ r • f a y) x u κ :=
  hf.clm_comp (r • ContinuousLinearMap.id 𝕜 F)

/-- **The bounds on a set**: along the principal filter of `s`, the derivative of order `j ≤ n`
is bounded by `C |u a| |κ a| ^ j` on `s`, with one constant `C`. -/
theorem exists_norm_iteratedFDeriv_le {s : Set α} (h : IsBigOJet 𝕜 n (𝓟 s) f x u κ) {j : ℕ}
    (hj : j ≤ n) : ∃ C, ∀ a ∈ s, ‖iteratedFDeriv 𝕜 j (f a) (x a)‖ ≤ C * (|u a| * |κ a| ^ j) := by
  obtain ⟨C, hC⟩ := (h.isBigO j hj).bound
  exact ⟨C, fun a ha ↦ by simpa [abs_mul, abs_pow] using eventually_principal.1 hC a ha⟩

end IsBigOJet

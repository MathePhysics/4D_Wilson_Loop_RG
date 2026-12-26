module

public import CoreLean.WilsonLoop.Core.BlockLineAverage
public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.BoundedFieldKernel

/-!
# Scalar stencils between the lattices of different scales

The linear parts at `U = 1` of the averages of the levels are, on every torus, the same finite
combinations of the values of the field at integer offsets from the image of the point (Core
`prop:relative-average`(viii): "One function for all scales").  Such a combination is a finitely
supported real function on the labels and the offsets, `LatticeStencil D D'`; a decimation `ι` of
the lattices, a map which scales the offsets (`IsScaling`), turns it into the operator
`(σ f)(d', y) = Σ_{d, v} σ_{d'}(d, v) f(d, ι(y) + v)` (`LatticeStencil.op`).

A bound of the `ℓ¹` norm of the coefficients and of the offsets (`LatticeStencil.IsBounded`) gives
the bound of the operator in the norm of the supremum, with the weights of a decaying kernel, and
the operators have continuous periodic symbols along growing tori (Supplement `S-sec:symbols`,
"Symbols").  In a composite the first stencil is scaled, and the bounds multiply.

## Main definitions

* `LatticeStencil D D'`, `LatticeStencil.op`, `LatticeStencil.comp`, `LatticeStencil.IsBounded`.

## Main statements

* `LatticeStencil.op_op`: the operator of a composite.
* `LatticeStencil.IsBounded.comp`: the bounds of a composite.
* `LatticeStencil.IsBounded.sum_mul_norm_op_le`: the weighted bound of the values.
* `LatticeStencil.exists_hasFibreSymbol_op`: the symbol.

## References

* Core `prop:relative-average`(viii); Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open AddAction Filter Finset

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths (ofs)

/-- **A scalar stencil** from the fields with the labels `D` to those with the labels `D'`: for
each label of the values finitely many real coefficients at the labels and the integer offsets of
the field. -/
abbrev LatticeStencil (D D' : Type*) := D' → (D × (Fin 4 → ℤ)) →₀ ℝ

namespace LatticeStencil

variable {D D' D'' : Type*} {n n' n'' : ℕ}

section Op

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- **The operator of a stencil** after the decimation `ι`:
`(σ f)(d', y) = Σ_{d, v} σ_{d'}(d, v) f(d, ι(y) + v)`. -/
def op (σ : LatticeStencil D D') (ι : Site n' → Site n) :
    (D × Site n → E) →ₗ[ℝ] (D' × Site n' → E) where
  toFun f b := Finsupp.linearCombination ℝ (fun e ↦ f (e.1, ofs (ι b.2) e.2)) (σ b.1)
  map_add' f g := funext fun b ↦ by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, sum_add_distrib]
  map_smul' c f := funext fun b ↦ by
    simp [Finsupp.linearCombination_apply, Finsupp.sum, smul_sum, smul_comm c]

variable {E}

theorem op_apply (σ : LatticeStencil D D') (ι : Site n' → Site n) (f : D × Site n → E)
    (b : D' × Site n') :
    σ.op E ι f b = Finsupp.linearCombination ℝ (fun e ↦ f (e.1, ofs (ι b.2) e.2)) (σ b.1) :=
  rfl

theorem op_apply_eq_sum (σ : LatticeStencil D D') (ι : Site n' → Site n) (f : D × Site n → E)
    (b : D' × Site n') :
    σ.op E ι f b = ∑ e ∈ (σ b.1).support, σ b.1 e • f (e.1, ofs (ι b.2) e.2) :=
  Finsupp.linearCombination_apply ..

@[simp]
theorem op_sub (σ τ : LatticeStencil D D') (ι : Site n' → Site n) :
    (σ - τ).op E ι = σ.op E ι - τ.op E ι :=
  LinearMap.ext fun _ ↦ funext fun b ↦
    (Finsupp.linearCombination ℝ _).map_sub (σ b.1) (τ b.1)

@[simp]
theorem op_add (σ τ : LatticeStencil D D') (ι : Site n' → Site n) :
    (σ + τ).op E ι = σ.op E ι + τ.op E ι :=
  LinearMap.ext fun _ ↦ funext fun b ↦
    (Finsupp.linearCombination ℝ _).map_add (σ b.1) (τ b.1)

@[simp]
theorem op_smul (r : ℝ) (σ : LatticeStencil D D') (ι : Site n' → Site n) :
    (r • σ).op E ι = r • σ.op E ι :=
  LinearMap.ext fun _ ↦ funext fun b ↦
    (Finsupp.linearCombination ℝ _).map_smul r (σ b.1)

@[simp]
theorem op_zero (ι : Site n' → Site n) : (0 : LatticeStencil D D').op E ι = 0 :=
  LinearMap.ext fun f ↦ funext fun b ↦
    (Finsupp.linearCombination ℝ fun e : D × (Fin 4 → ℤ) ↦ f (e.1, ofs (ι b.2) e.2)).map_zero

/-- **The composite of two stencils**, the offsets of the first scaled by `k`. -/
def comp (σ' : LatticeStencil D' D'') (σ : LatticeStencil D D') (k : ℤ) : LatticeStencil D D'' :=
  fun d ↦ Finsupp.linearCombination ℝ
    (fun e : D' × (Fin 4 → ℤ) ↦ (σ e.1).mapDomain fun a ↦ (a.1, k • e.2 + a.2)) (σ' d)

/-- **The operator of a composite**: the values of the operator of `σ` after the decimation `ι`,
which scales the offsets by `k`, are read at the offsets of `σ'` after `ι'`. -/
theorem op_op {σ' : LatticeStencil D' D''} {σ : LatticeStencil D D'} {k : ℤ}
    {ι : Site n' → Site n} (hι : IsScaling k ι) (ι' : Site n'' → Site n') (f : D × Site n → E) :
    σ'.op E ι' (σ.op E ι f) = (σ'.comp σ k).op E (ι ∘ ι') f := by
  funext b
  have key : Finsupp.linearCombination ℝ (fun e : D' × (Fin 4 → ℤ) ↦
      σ.op E ι f (e.1, ofs (ι' b.2) e.2)) =
      Finsupp.linearCombination ℝ (fun e : D × (Fin 4 → ℤ) ↦ f (e.1, ofs (ι (ι' b.2)) e.2)) ∘ₗ
        Finsupp.linearCombination ℝ fun e : D' × (Fin 4 → ℤ) ↦
          (σ e.1).mapDomain fun a ↦ (a.1, k • e.2 + a.2) := by
    refine Finsupp.lhom_ext fun e r ↦ ?_
    rw [LinearMap.comp_apply, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      map_smul, Finsupp.linearCombination_mapDomain, op_apply]
    have h : (fun a : D × (Fin 4 → ℤ) ↦ f (a.1, ofs (ι (ofs (ι' b.2) e.2)) a.2)) =
        (fun a ↦ f (a.1, ofs (ι (ι' b.2)) a.2)) ∘ fun a ↦ (a.1, k • e.2 + a.2) := funext fun a ↦ by
      rw [Function.comp_apply, hι]
      congr 2
      funext μ
      simp [ofs, add_assoc]
    rw [h]
  exact LinearMap.congr_fun key (σ' b.1)

end Op

/-! ### The bounds -/

/-- **The bounds of a stencil**: the sum of the coefficients in absolute value, at every label of
the values, is at most `M`, and the offsets are at most `R`. -/
structure IsBounded (σ : LatticeStencil D D') (M : ℝ) (R : ℕ) : Prop where
  /-- The bound of the coefficients. -/
  sum_abs_le (d : D') : ((σ d).sum fun _ r ↦ |r|) ≤ M
  /-- The bound of the offsets. -/
  abs_le (d : D') : ∀ e ∈ (σ d).support, ∀ μ, |e.2 μ| ≤ R

section Finsupp

variable {X Y : Type*}

theorem sum_abs_add_le (c c' : X →₀ ℝ) :
    ((c + c').sum fun _ r ↦ |r|) ≤ (c.sum fun _ r ↦ |r|) + c'.sum fun _ r ↦ |r| := by
  classical
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ fun _ _ ↦ abs_zero,
    Finsupp.sum_of_support_subset c subset_union_left _ fun _ _ ↦ abs_zero,
    Finsupp.sum_of_support_subset c' subset_union_right _ fun _ _ ↦ abs_zero, ← sum_add_distrib]
  exact sum_le_sum fun x _ ↦ abs_add_le _ _

theorem sum_abs_smul (r : ℝ) (c : X →₀ ℝ) :
    ((r • c).sum fun _ s ↦ |s|) = |r| * c.sum fun _ s ↦ |s| := by
  rw [Finsupp.sum_smul_index fun _ ↦ abs_zero, Finsupp.sum, Finsupp.sum, mul_sum]
  exact sum_congr rfl fun x _ ↦ abs_mul _ _

theorem sum_abs_sum_le {I : Type*} (s : Finset I) (c : I → X →₀ ℝ) :
    ((∑ i ∈ s, c i).sum fun _ r ↦ |r|) ≤ ∑ i ∈ s, (c i).sum fun _ r ↦ |r| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (sum_abs_add_le _ _).trans (add_le_add_right ih _)

theorem sum_abs_mapDomain_le (φ : X → Y) (c : X →₀ ℝ) :
    ((c.mapDomain φ).sum fun _ r ↦ |r|) ≤ c.sum fun _ r ↦ |r| := by
  refine (sum_abs_sum_le _ _).trans (sum_le_sum fun x _ ↦ ?_)
  rw [Finsupp.sum_single_index abs_zero]

end Finsupp

namespace IsBounded

variable {σ τ : LatticeStencil D D'} {M M' : ℝ} {R R' : ℕ}

theorem mono (h : σ.IsBounded M R) (hM : M ≤ M') (hR : R ≤ R') : σ.IsBounded M' R' where
  sum_abs_le d := (h.sum_abs_le d).trans hM
  abs_le d e he μ := (h.abs_le d e he μ).trans (by exact_mod_cast hR)

theorem congr (h : σ.IsBounded M R) (hσ : ∀ d, σ d = τ d) : τ.IsBounded M R :=
  funext hσ ▸ h

theorem nonneg [Nonempty D'] (h : σ.IsBounded M R) : 0 ≤ M :=
  (sum_nonneg fun _ _ ↦ abs_nonneg _).trans (h.sum_abs_le (Classical.arbitrary D'))

theorem zero : (0 : LatticeStencil D D').IsBounded 0 0 where
  sum_abs_le _ := by simp
  abs_le _ _ he := by simp at he

theorem add (h : σ.IsBounded M R) (h' : τ.IsBounded M' R) : (σ + τ).IsBounded (M + M') R where
  sum_abs_le d := (sum_abs_add_le _ _).trans (add_le_add (h.sum_abs_le d) (h'.sum_abs_le d))
  abs_le d e he := by
    classical
    rcases mem_union.1 (Finsupp.support_add he) with he | he
    exacts [h.abs_le d e he, h'.abs_le d e he]

theorem smul (h : σ.IsBounded M R) (r : ℝ) : (r • σ).IsBounded (|r| * M) R where
  sum_abs_le d := (sum_abs_smul r (σ d)).trans_le
    (mul_le_mul_of_nonneg_left (h.sum_abs_le d) (abs_nonneg r))
  abs_le d e he := h.abs_le d e (Finsupp.support_smul he)

theorem sub (h : σ.IsBounded M R) (h' : τ.IsBounded M' R) : (σ - τ).IsBounded (M + M') R := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem sum {I : Type*} {s : Finset I} {σ : I → LatticeStencil D D'} {M : I → ℝ}
    (h : ∀ i ∈ s, (σ i).IsBounded (M i) R) : (∑ i ∈ s, σ i).IsBounded (∑ i ∈ s, M i) R where
  sum_abs_le d := by
    rw [Finset.sum_apply d s σ]
    exact (sum_abs_sum_le _ _).trans (sum_le_sum fun i hi ↦ (h i hi).sum_abs_le d)
  abs_le d e he := by
    classical
    rw [Finset.sum_apply d s σ] at he
    obtain ⟨i, hi, he⟩ := mem_biUnion.1 (Finsupp.support_finsetSum he)
    exact (h i hi).abs_le d e he

theorem single {e : D' → D × (Fin 4 → ℤ)} (he : ∀ d μ, |(e d).2 μ| ≤ R) (r : ℝ) :
    IsBounded (fun d ↦ Finsupp.single (e d) r) |r| R where
  sum_abs_le d := (Finsupp.sum_single_index abs_zero).le
  abs_le d a ha := by
    rw [mem_singleton.1 (Finsupp.support_single_subset ha)]
    exact he d

/-- **The bounds of a composite**: those of the coefficients multiply, and the offsets of the
first stencil are scaled. -/
theorem comp {σ' : LatticeStencil D' D''} {k : ℕ} (h' : σ'.IsBounded M' R')
    (h : σ.IsBounded M R) (hM : 0 ≤ M) : (σ'.comp σ k).IsBounded (M' * M) (k * R' + R) where
  sum_abs_le d := by
    rw [LatticeStencil.comp, Finsupp.linearCombination_apply]
    refine (sum_abs_sum_le _ _).trans ?_
    calc _ ≤ ∑ e ∈ (σ' d).support, |σ' d e| * M := sum_le_sum fun e _ ↦ by
          rw [sum_abs_smul]
          exact mul_le_mul_of_nonneg_left ((sum_abs_mapDomain_le _ _).trans (h.sum_abs_le _))
            (abs_nonneg _)
      _ ≤ M' * M := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (h'.sum_abs_le d) hM
  abs_le d e he μ := by
    classical
    rw [LatticeStencil.comp, Finsupp.linearCombination_apply] at he
    obtain ⟨a, ha, he⟩ := mem_biUnion.1 (Finsupp.support_finsetSum he)
    obtain ⟨b, hb, rfl⟩ := mem_image.1
      (Finsupp.mapDomain_support (Finsupp.support_smul he))
    have h1 := h'.abs_le d a ha μ
    have h2 := h.abs_le a.1 b hb μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ h2)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)

/-- **The weighted bound of the values of the operator of a stencil**: if at the points which the
stencil reads the weighted sums of the norms of the fields `g_i` are at most `C`, they are at most
`M C` for the values. -/
theorem sum_mul_norm_op_le {E I : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (h : σ.IsBounded M R) {ι : Site n' → Site n} (b : D' × Site n') {s : Finset I} {w : I → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {g : I → D × Site n → E} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ d (v : Fin 4 → ℤ), (∀ μ, |v μ| ≤ R) →
      ∑ i ∈ s, w i * ‖g i (d, ofs (ι b.2) v)‖ ≤ C) :
    ∑ i ∈ s, w i * ‖σ.op E ι (g i) b‖ ≤ M * C := by
  calc _ ≤ ∑ i ∈ s, w i * ∑ e ∈ (σ b.1).support, |σ b.1 e| * ‖g i (e.1, ofs (ι b.2) e.2)‖ :=
        sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (by
          rw [op_apply_eq_sum]
          exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun e _ ↦ by
            rw [norm_smul, Real.norm_eq_abs])) (hw i hi)
    _ = ∑ e ∈ (σ b.1).support, |σ b.1 e| *
          ∑ i ∈ s, w i * ‖g i (e.1, ofs (ι b.2) e.2)‖ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun e _ ↦ sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ e ∈ (σ b.1).support, |σ b.1 e| * C := sum_le_sum fun e he ↦
        mul_le_mul_of_nonneg_left (hC _ _ (h.abs_le _ e he)) (abs_nonneg _)
    _ ≤ M * C := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h.sum_abs_le _) hC0

end IsBounded

/-! ### The symbol -/

section Symbol

attribute [local instance] AddAction.prodSnd

variable [Finite D] {α : Type*} {l : Filter α} {K N N' : α → ℕ} [∀ a, NeZero (K a)]
  [∀ a, NeZero (N a)] [∀ a, AddAction (Site (K a)) (Site (N a))] {C C' : Type*} [Finite C]
  [Finite C'] [Finite D'] {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℂ V]

/-- **The operators of a stencil have a continuous periodic symbol along growing tori** (Supplement
`S-sec:symbols`, "Symbols"), in affine integer charts of the source and charts of the values whose
points in the cell at the origin have the integer coordinates `o'` after the decimations. -/
theorem exists_hasFibreSymbol_op (e : RealForm E V)
    [TopologicalSpace ((D × C → V) →ₗ[ℂ] (C' → V))] [ContinuousAdd ((D × C → V) →ₗ[ℂ] (C' → V))]
    [ContinuousSMul ℂ ((D × C → V) →ₗ[ℂ] (C' → V))] (hK : Tendsto K l atTop) {s : ℕ}
    (hN : ∀ a, s * K a = N a) {o : C → Fin 4 → ℤ}
    {c : ∀ a, FundamentalChart (Site (K a)) C (Site (N a))}
    (hc : ∀ a, (c a).IsAffineIntChart s o)
    [∀ a, AddAction (Site (K a)) (D' × Site (N' a))]
    {c' : ∀ a, FundamentalChart (Site (K a)) C' (D' × Site (N' a))}
    {ι : ∀ a, Site (N' a) → Site (N a)} {r : C' → D'} {o' : C' → Fin 4 → ℤ}
    (hι : ∀ a b, ((c' a).equiv (0, b)).1 = r b ∧
      ι a ((c' a).equiv (0, b)).2 = fun μ ↦ ((o' b μ : ℤ) : ZMod (N a)))
    (σ : LatticeStencil D D') :
    ∃ t : EuclideanSpace ℝ (Fin 4) → (D × C → V) →ₗ[ℂ] (C' → V),
      Continuous t ∧ MomentumPeriodic t ∧ HasFibreSymbol l (fun a ↦ (c a).prodSnd D) c'
        (fun a ↦ (RealForm.pi fun _ : D × Site (N a) ↦ e).extendHom
          (RealForm.pi fun _ : D' × Site (N' a) ↦ e) (σ.op E (ι a))) t := by
  classical
  have := Fintype.ofFinite D
  have := Fintype.ofFinite D'
  let T : Finset (Fin 4 → ℤ) := univ.biUnion fun d ↦ (σ d).support.image Prod.snd
  obtain ⟨t, ht, htp, h⟩ := exists_hasFibreSymbol_funLeft_comp_stencilOp (V := V) (W := V) (l := l)
    hK hN hc (fun a (b : D' × Site (N' a)) ↦ (b.1, ι a b.2)) (r := r) (o' := o')
    (fun a b ↦ Prod.ext (hι a b).1 (hι a b).2) (Set.toFinite _) (fun v : T ↦ v.1)
    fun v d' d ↦ ((σ d' (d, v.1) : ℝ) : ℂ) • LinearMap.id
  refine ⟨t, ht, htp, h.mono fun a ha q ↦ ?_⟩
  rw [← ha q]
  congr 1
  refine RealForm.ext_incl (RealForm.pi fun _ : D × Site (N a) ↦ e) fun f ↦ funext fun b ↦ ?_
  rw [RealForm.extendHom_incl, LinearMap.comp_apply, LinearMap.funLeft_apply, stencilOp_apply,
    RealForm.pi_incl_apply, op_apply_eq_sum, map_sum]
  have hT : (σ b.1).support ⊆ univ ×ˢ T := fun x hx ↦ mem_product.2 ⟨mem_univ _,
    mem_biUnion.2 ⟨b.1, mem_univ _, mem_image_of_mem _ hx⟩⟩
  rw [sum_subset hT fun x _ hx ↦ by rw [Finsupp.notMem_support_iff.1 hx, zero_smul, map_zero],
    sum_product_right, ← sum_coe_sort]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun d _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.id_apply, RealForm.pi_incl_apply, map_smul,
    ← Complex.coe_smul]
  rfl

end Symbol

end LatticeStencil

end CoreLean.WilsonLoop

module

public import CoreLean.BlockInverseLocalRef
public import CoreLean.UnitInverseExt

@[expose] public section

/-! # `lem:unit-inverse-walks`(i): an operator on the data on a set of bonds and its kernel

BALABAN_CORE.tex, l. 10763. The bonds of `S` all have the scale `n`, so the kernel of an operator on the data on a
finite set `s` of bonds is formed without scalings (unlike `BlockInverseScale`): the entry `𝒜[c, c']` as an operator
on `ℂ^{N×N}` (`flat`), `uKer`. With `f ↦ (flat f(c))_{c ∈ s}` (`uIn`) and its inverse extended by `0` (`uUn`),
`uIn∘F∘1_s = 𝒦∘uIn` if the entries of `F` on `s` form `𝒦` (`uIn_comp_eq`); so if `𝒦` is invertible and the solutions
of `𝒦u = δ_{c'}w` satisfy `‖u(c)‖ ≤ C(c, c')‖w‖`, `F` is invertible on the functions on `s` with an inverse
`Γ = 1_sΓ1_s` whose entries are at most `√NC(c, c')` (`unscaled_inverse`, the factor `√N` comparing the operator norm
of `ℂ^{N×N}` with that of the matrices). The pairing of `uIn` is `⟨uIn f, uIn g⟩ = NΣ_{c ∈ s}ntr(f(c)^*g(c))`
(`inner_uIn`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SequenceIndex
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {R : Set (LBond S)} [Fintype R] (s : Finset R)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- `f ↦ (flat f(c))_{c ∈ s}`. -/
def uIn : (LBond S → Mat) →ₗ[ℂ] L2 s EN where
  toFun f := WithLp.toLp 2 fun k => flat (f k.1.1)
  map_add' f g := PiLp.ext fun k => by simp
  map_smul' a f := PiLp.ext fun k => by simp

/-- The inverse of `uIn`, extended by `0` off `s`. -/
def uUn : L2 s EN →ₗ[ℂ] (LBond S → Mat) where
  toFun u b := if h : b ∈ sBonds s then flat.symm (u.ofLp ⟨⟨b, h.1⟩, h.2⟩) else 0
  map_add' u v := funext fun b => by
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add]
    split_ifs <;> simp
  map_smul' a u := funext fun b => by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
    split_ifs <;> simp

lemma uIn_apply (f : LBond S → Mat) (k : s) : (uIn s f).ofLp k = flat (f k.1.1) := rfl

lemma uUn_apply_mem (u : L2 s EN) (k : s) : uUn s u k.1.1 = flat.symm (u.ofLp k) := by
  show (if h : k.1.1 ∈ sBonds s then _ else 0) = _
  rw [dite_cond_eq_true (eq_true (mem_sBonds s k))]

lemma uUn_apply_not (u : L2 s EN) {b : LBond S} (hb : b ∉ sBonds s) : uUn s u b = 0 := by
  show (if h : b ∈ sBonds s then _ else 0) = _
  rw [dite_cond_eq_false (eq_false hb)]

/-- `uIn∘uUn = 1`. -/
lemma uIn_uUn (u : L2 s EN) : uIn s (uUn s u) = u := by
  refine PiLp.ext fun k => ?_
  show (uIn s (uUn s u)).ofLp k = u.ofLp k
  rw [uIn_apply, uUn_apply_mem, LinearEquiv.apply_symm_apply]

/-- `uUn∘uIn = 1_s`. -/
lemma uUn_uIn (f : LBond S → Mat) : uUn s (uIn s f) = restrBonds (sBonds s) f := by
  funext b
  rw [restr_apply]
  by_cases hb : b ∈ sBonds s
  · rw [if_pos hb, ← sElem_val s hb, uUn_apply_mem, uIn_apply, LinearEquiv.symm_apply_apply]
  · rw [if_neg hb, uUn_apply_not s _ hb]

/-- The outputs are read on `s`. -/
lemma uIn_restr (g : LBond S → Mat) : uIn s (restrBonds (sBonds s) g) = uIn s g := by
  refine PiLp.ext fun k => ?_
  show (uIn s _).ofLp k = (uIn s g).ofLp k
  rw [uIn_apply, uIn_apply, restr_apply, if_pos (mem_sBonds s k)]

lemma restr_uUn (u : L2 s EN) : restrBonds (sBonds s) (uUn s u) = uUn s u := by
  funext b
  rw [restr_apply]
  split_ifs with hb
  · rfl
  · rw [uUn_apply_not s _ hb]

/-- **`uIn` is injective on the functions on `s`.** -/
lemma eq_of_uIn {g₁ g₂ : LBond S → Mat} (h₁ : restrBonds (sBonds s) g₁ = g₁) (h₂ : restrBonds (sBonds s) g₂ = g₂)
    (h : uIn s g₁ = uIn s g₂) : g₁ = g₂ := by
  funext b
  by_cases hb : b ∈ sBonds s
  · have hk := congrArg (fun v : L2 s EN => v.ofLp (sElem s hb)) h
    simp only [uIn_apply, sElem_val] at hk
    exact flat.injective hk
  · rw [← h₁, ← h₂, restr_apply, restr_apply, if_neg hb, if_neg hb]

/-- **The kernel** of an operator on the data on `s`: `flat Z ↦ flat(𝒜[c, c']Z)`. -/
def uKer (A : Dat) : s → s → (EN →L[ℂ] EN) :=
  fun k k' => LinearMap.toContinuousLinearMap
    { toFun := fun v => flat (entry A k.1.1 k'.1.1 (flat.symm v))
      map_add' := fun v w => by rw [map_add, entry_add_arg, map_add]
      map_smul' := fun a v => by
        rw [RingHom.id_apply, LinearEquiv.map_smul flat.symm a v, entry_smul, LinearEquiv.map_smul] }

lemma uKer_apply (A : Dat) (k k' : s) (Z : Mat) : uKer s A k k' (flat Z) = flat (entry A k.1.1 k'.1.1 Z) := by
  simp only [uKer, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.symm_apply_apply]

/-- **The norm of a kernel entry** is at most `√N` times the operator-norm bound of the matrix entry. -/
lemma norm_uKer_le (A : Dat) (k k' : s) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ Z : Mat, ‖entry A k.1.1 k'.1.1 Z‖ ≤ b * ‖Z‖) : ‖uKer s A k k'‖ ≤ Real.sqrt N * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hb) fun v => ?_
  set Z := flat.symm v with hZ
  have hv : v = flat Z := by rw [hZ, LinearEquiv.apply_symm_apply]
  have hZv : ‖Z‖ ≤ ‖v‖ := by
    have h1 := opNorm_le_sqrt_mul_hs Z
    rwa [← norm_flat, ← hv] at h1
  rw [hv, uKer_apply, norm_flat, ← hv]
  calc Real.sqrt N * hs (entry A k.1.1 k'.1.1 Z) ≤ Real.sqrt N * (b * ‖Z‖) :=
        mul_le_mul_of_nonneg_left ((hs_le_opNorm (NeZero.pos N) _).trans (h Z)) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt N * (b * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZv hb) (Real.sqrt_nonneg _)
    _ = Real.sqrt N * b * ‖v‖ := by ring

/-- **The kernel**: if the entries of `F` on `s` form `𝒦`, then `uIn∘F∘1_s = 𝒦∘uIn`. -/
lemma uIn_comp_eq (F : Dat) (Kf : s → s → (EN →L[ℂ] EN))
    (hK : ∀ (k k' : s) (Z : Mat), Kf k k' (flat Z) = flat (entry F k.1.1 k'.1.1 Z))
    (f : LBond S → Mat) : uIn s (F (restrBonds (sBonds s) f)) = kerApply Kf (uIn s f) := by
  refine PiLp.ext fun k => ?_
  show (uIn s _).ofLp k = (kerApply Kf (uIn s f)).ofLp k
  rw [uIn_apply, kerApply_apply, restr_eq_sum, map_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [uIn_apply, hK]
  rfl

lemma uIn_single (k' : s) (Z : Mat) : uIn s (Pi.single k'.1.1 Z) = single k' (flat Z) := by
  refine PiLp.ext fun k => ?_
  show (uIn s _).ofLp k = (single k' _).ofLp k
  rw [uIn_apply]
  simp only [single, WithLp.ofLp_toLp]
  by_cases h : k = k'
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hne : k.1.1 ≠ k'.1.1 := fun he => h (val_val_injective s he)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h, map_zero]

/-- **The pairing of `uIn`**: `⟨uIn f, uIn g⟩ = NΣ_{c ∈ s}ntr(f(c)^*g(c))`. -/
lemma inner_uIn (f g : LBond S → Mat) :
    (inner ℂ (uIn s f) (uIn s g) : ℂ) = N * ∑ k : s, ntr ((f k.1.1).conjTranspose * g k.1.1) := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [uIn_apply, uIn_apply, inner_flat_ntr]

/-- **The norm of `uIn`**: `‖uIn f‖² = NΣ_{c ∈ s}|f(c)|²`. -/
lemma norm_uIn_sq (f : LBond S → Mat) : ‖uIn s f‖ ^ 2 = N * ∑ k : s, hs2 (f k.1.1) := by
  rw [norm_sq_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [uIn_apply, norm_flat, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hs_sq]

/-- **The inverse from the kernel**: if `F = 1_sF1_s` has the kernel `𝒦` on `s`, `𝒦` is invertible, and the solutions
of `𝒦u = δ_{c'}w` satisfy `‖u(c)‖ ≤ C(c, c')‖w‖`, then `F` is invertible on the functions on `s`, with an inverse
`Γ = 1_sΓ1_s` whose entries are at most `√NC(c, c')`. -/
theorem unscaled_inverse (F : Dat) (hFl : (restrBonds (sBonds s)).comp F = F)
    (hFr : F.comp (restrBonds (sBonds s)) = F) (Kf : s → s → (EN →L[ℂ] EN))
    (hK : ∀ (k k' : s) (Z : Mat), Kf k k' (flat Z) = flat (entry F k.1.1 k'.1.1 Z))
    (hbij : Function.Bijective (kerLin Kf)) (C : s → s → ℝ) (hC0 : ∀ k k', 0 ≤ C k k')
    (hC : ∀ (k k' : s) (u : L2 s EN) (w : EN), kerApply Kf u = single k' w → ‖u.ofLp k‖ ≤ C k k' * ‖w‖) :
    ∃ Γ : Dat, F.comp Γ = restrBonds (sBonds s) ∧ Γ.comp F = restrBonds (sBonds s) ∧
      Γ.comp (restrBonds (sBonds s)) = Γ ∧ (restrBonds (sBonds s)).comp Γ = Γ ∧
      ∀ (k k' : s) (Z : Mat), ‖entry Γ k.1.1 k'.1.1 Z‖ ≤ Real.sqrt N * C k k' * ‖Z‖ := by
  let e := LinearEquiv.ofBijective (kerLin Kf) hbij
  have he : ∀ x, e x = kerApply Kf x := fun _ => rfl
  let Γ : Dat := LinearMap.toContinuousLinearMap (uUn s ∘ₗ e.symm.toLinearMap ∘ₗ uIn s)
  have hΓ : ∀ g, Γ g = uUn s (e.symm (uIn s g)) := fun _ => rfl
  have hFrf : ∀ f, F (restrBonds (sBonds s) f) = F f := fun f => by
    rw [← ContinuousLinearMap.comp_apply, hFr]
  refine ⟨Γ, ?_, ?_, ?_, ?_, ?_⟩
  · ext1 g
    rw [ContinuousLinearMap.comp_apply, hΓ]
    refine eq_of_uIn s ?_ (restr_restr_self s g) ?_
    · rw [← ContinuousLinearMap.comp_apply, hFl]
    · rw [← restr_uUn, uIn_comp_eq s F Kf hK, uIn_uUn, ← he, LinearEquiv.apply_symm_apply, uIn_restr]
  · ext1 f
    rw [ContinuousLinearMap.comp_apply, hΓ, ← hFrf, uIn_comp_eq s F Kf hK, ← he, LinearEquiv.symm_apply_apply,
      uUn_uIn]
  · ext1 g
    rw [ContinuousLinearMap.comp_apply, hΓ, hΓ, uIn_restr]
  · ext1 g
    rw [ContinuousLinearMap.comp_apply, hΓ, restr_uUn]
  · intro k k' Z
    set u := e.symm (single k' (flat Z)) with hu
    have hsol : kerApply Kf u = single k' (flat Z) := by rw [← he, hu, LinearEquiv.apply_symm_apply]
    have hent : entry Γ k.1.1 k'.1.1 Z = flat.symm (u.ofLp k) := by
      unfold entry
      rw [hΓ, uIn_single, uUn_apply_mem]
    have hw : ‖flat Z‖ ≤ Real.sqrt N * ‖Z‖ := by
      rw [norm_flat]
      exact mul_le_mul_of_nonneg_left (hs_le_opNorm (NeZero.pos N) Z) (Real.sqrt_nonneg _)
    have hu' : ‖flat.symm (u.ofLp k)‖ ≤ ‖u.ofLp k‖ := by
      have h := opNorm_le_sqrt_mul_hs (flat.symm (u.ofLp k))
      rwa [← norm_flat, LinearEquiv.apply_symm_apply] at h
    rw [hent]
    calc ‖flat.symm (u.ofLp k)‖ ≤ C k k' * ‖flat Z‖ := hu'.trans (hC k k' u (flat Z) hsol)
      _ ≤ C k k' * (Real.sqrt N * ‖Z‖) := mul_le_mul_of_nonneg_left hw (hC0 k k')
      _ = Real.sqrt N * C k k' * ‖Z‖ := by ring

omit [NeZero N] in
lemma conjKer_zero' {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : ι → ℝ) (K : ι → ι → (V →L[ℂ] V)) : conjKer 0 ρ K = K := by
  funext c c'
  simp [conjKer]

omit [NeZero N] in
/-- `|re⟨μ, 𝒦μ⟩| ≤ M‖μ‖²` for a kernel with `OpBound 𝒦 M`. -/
lemma re_inner_le_of_opBound {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {K : ι → ι → (V →L[ℂ] V)} {M : ℝ} (hK : OpBound K M) (μ : L2 ι V) :
    |RCLike.re (inner ℂ μ (kerApply K μ))| ≤ M * ‖μ‖ ^ 2 := by
  calc |RCLike.re (inner ℂ μ (kerApply K μ))| ≤ ‖(inner ℂ μ (kerApply K μ) : ℂ)‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖μ‖ * ‖kerApply K μ‖ := norm_inner_le_norm _ _
    _ ≤ ‖μ‖ * (M * ‖μ‖) := mul_le_mul_of_nonneg_left (hK μ) (norm_nonneg _)
    _ = M * ‖μ‖ ^ 2 := by ring

variable {G : GaugeGroup N} (hG : G.LieInput)

open KernelEmbed WalkLocal in
/-- **The local inverse on the bonds of `S_□`** (`lem:unit-inverse-walks`(i), core l. 10763, through
`lem:local-inverse`(ii)): on a set `R` of bonds, a reference kernel `K₀` on `𝔤^c` (decay `κe^{-δd}`, real on `𝔤`,
coercive with `γ` there), a kernel `K` with `K - K₀` small for the rates up to `θ₀`, and the shift `m ≥ γ` off `𝔤^c`.
If an operator `A` on the data has the entries of `K̂ + mP_{Wᗮ}` on `s ⊂ R`, and `F = 1_sF1_s` differs from it there by
entries at most `εe^{-δ'd}`, with `K'√Nε ≤ γ/8`, then `F` is invertible on the functions on `s`, the inverse has the
entries `√N(2/γ)e^{-θd}`, `θ = min{θ₀, δ/2, γδ/(6(κ + m)K)}`, and `re Σ_{c ∈ s}tr f(c)^*(Ff)(c) ≥ ¾γΣ_{c ∈ s}|f(c)|²`. -/
theorem unit_local_inverse
    (K₀ K : R → R → (lieCE hG →L[ℂ] lieCE hG))
    {δ κ γ m δ' θ₀ ε Kc Kc' : ℝ} (hδ : 0 < δ) (hκ : 0 ≤ κ) (hγ : 0 < γ) (hγm : γ ≤ m) (hθ₀ : 0 < θ₀)
    (hθ₀' : θ₀ ≤ δ' / 2) (hε : 0 ≤ ε) (hKc : 0 < Kc)
    (hrow : ∀ c : R, ∑ c' : R, Real.exp (-(δ / 4) * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val)) ≤
      Kc)
    (hrow' : ∀ c : R, ∑ c' : R,
      Real.exp (-(δ' / 2) * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val)) ≤ Kc')
    (hdecay : ∀ c p : R, ‖K₀ c p‖ ≤ κ * Real.exp (-(δ * dB S (layerInitialCenter c.val) (layerInitialCenter p.val))))
    (hreal : ∀ μ : L2 R (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) → ∀ c, (kerApply K₀ μ).ofLp c ∈ lieW hG)
    (hpos : ∀ μ : L2 R (lieCE hG), (∀ c, μ.ofLp c ∈ lieW hG) →
      γ * (∑ c, hs2 (retainedKernelValue (μ.ofLp c))) ≤
        (∑ c, ntr (retainedKernelValue (μ.ofLp c) * retainedKernelValue ((kerApply K₀ μ).ofLp c))).re)
    (hpert : ∀ (y : Bp S) (r : ℝ), 0 ≤ r → r ≤ θ₀ →
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) r (fun c : R => dB S (layerInitialCenter c.val) y) (K - K₀))
        (γ / 8))
    (F A : Dat) (hFl : (restrBonds (sBonds s)).comp F = F) (hFr : F.comp (restrBonds (sBonds s)) = F)
    (hA : ∀ (k k' : s) (Z : Mat),
      (embK (lieCE hG) K + compK (lieCE hG) m : R → R → (EN →L[ℂ] EN)) k.1 k'.1 (flat Z) =
        flat (entry A k.1.1 k'.1.1 Z))
    (hE : ∀ k k' : s, ‖uKer s (A - F) k k'‖ ≤
        ε * Real.exp (-(δ' * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1))))
    (hsmall : Kc' * ε ≤ γ / 8) (y₀ : Bp S) :
    let θ := min θ₀ (min (δ / 2) (γ * δ / (6 * (κ + m) * Kc)))
    (∃ Γ : Dat, F.comp Γ = restrBonds (sBonds s) ∧ Γ.comp F = restrBonds (sBonds s) ∧
      Γ.comp (restrBonds (sBonds s)) = Γ ∧ (restrBonds (sBonds s)).comp Γ = Γ ∧
      ∀ (k k' : s) (Z : Mat), ‖entry Γ k.1.1 k'.1.1 Z‖ ≤
        Real.sqrt N * (2 / γ * Real.exp (-(θ * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1)))) *
          ‖Z‖) ∧
    ∀ f : LBond S → Mat, 3 / 4 * γ * ∑ k : s, hs2 (f k.1.1) ≤
      (∑ k : s, ntr ((f k.1.1).conjTranspose * F f k.1.1)).re := by
  intro θ
  letI : PseudoMetricSpace (Bp S) := bpMetric S
  let fe : R → Bp S := fun c => layerInitialCenter c.val
  have hdist : ∀ c c' : R, dist (fe c) (fe c') = dB S (layerInitialCenter c.val) (layerInitialCenter c'.val) :=
    fun _ _ => rfl
  have hm : 0 ≤ m := hγ.le.trans hγm
  have hK : ∀ c, ∑ c', Real.exp (-(δ / 4) * dist (fe c) (fe c')) ≤ Kc := fun c => hrow c
  have hK' : ∀ c, ∑ c', Real.exp (-(δ' / 2) * dist (fe c) (fe c')) ≤ Kc' := fun c => hrow' c
  -- the reference kernel and its perturbation
  set T0 := embK (lieCE hG) K₀ + compK (lieCE hG) m with hT0
  set T1 := embK (lieCE hG) (K - K₀) with hT1
  have ha : ∀ c c', ‖T0 c c'‖ ≤ (κ + m) * Real.exp (-δ * dist (fe c) (fe c')) := by
    intro c c'
    rw [neg_mul]
    exact decay_embK (lieCE hG) (fun c c' => dist (fe c) (fe c')) (fun c => dist_self _) hm
      (fun c c' => by rw [hdist]; exact hdecay c c') c c'
  have hcoer : ∀ μ : L2 R EN, γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply T0 μ)) :=
    coercive_embK (lieCE hG) hγ.le hγm (retainedKernel_coercive hG K₀ hreal hpos)
  have hc : ∀ (y : Bp S) (r : ℝ), 0 ≤ r → r ≤ θ₀ → OpBound (conjKer r (fun c => dist (fe c) y) T1) (γ / 8) := by
    intro y r h0 h1
    rw [hT1, conjKer_embK]
    exact opBound_embK (lieCE hG) (by positivity) (hpert y r h0 h1)
  -- the error
  set E := uKer s (A - F) with hEdef
  have hE' : ∀ c c' : s, ‖E c c'‖ ≤ ε * Real.exp (-δ' * dist (fe c) (fe c')) := by
    intro c c'
    rw [hdist, neg_mul]
    exact hE c c'
  have hκm : 0 < κ + m := by linarith
  have hL := local_inverse_ii (κ := κ + m) s fe hδ hκm hγ hθ₀ hθ₀' hKc hε hK hK' hsmall T0 T1 ha hcoer hc E hE'
  -- the kernel of `F`
  have hKf : ∀ (k k' : s) (Z : Mat), (compress s T0 + (compress s T1 - E)) k k' (flat Z) =
      flat (entry F k.1.1 k'.1.1 Z) := by
    intro k k' Z
    have hsum : T0 k.1 k'.1 + T1 k.1 k'.1 =
        (embK (lieCE hG) K + compK (lieCE hG) m : R → R → (EN →L[ℂ] EN)) k.1 k'.1 := by
      rw [hT0, hT1, embK_sub]
      simp only [Pi.add_apply, Pi.sub_apply]
      abel
    have e : (compress s T0 + (compress s T1 - E)) k k' = (T0 k.1 k'.1 + T1 k.1 k'.1) - E k k' := by
      simp only [compress, Pi.add_apply, Pi.sub_apply]
      abel
    rw [e, hsum, ContinuousLinearMap.sub_apply, hA, hEdef, uKer_apply, entry_sub, map_sub, sub_sub_cancel]
  refine ⟨?_, fun f => ?_⟩
  · obtain ⟨Γ, h1, h2, h3, h4, h5⟩ := unscaled_inverse s F hFl hFr _ hKf hL.1
      (fun k k' => 2 / γ * Real.exp (-(θ * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1))))
      (fun k k' => by positivity)
      (fun k k' u w hu => by
        have h := hL.2 k k' u w hu
        rw [← neg_mul]
        exact h)
    exact ⟨Γ, h1, h2, h3, h4, h5⟩
  · -- the positivity: `𝒯₀` coercive, `𝒯₁` and `E` at most `γ/8` each
    set μ := uIn s f with hμ
    have hT1b : OpBound (compress s T1) (γ / 8) := by
      have h := hc y₀ 0 le_rfl hθ₀.le
      rw [conjKer_zero'] at h
      exact compress_opBound s h
    have hEb : OpBound E (Kc' * ε) := by
      have h := local_inverse_i (fun c : s => fe c) hε
        (fun c => (le_trans (by
          rw [Finset.sum_coe_sort s (fun c' => Real.exp (-(δ' / 2) * dist (fe (c : R)) (fe c')))]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le)
          (hK' c))) E hE' y₀ le_rfl (hθ₀.le.trans hθ₀')
      rwa [conjKer_zero'] at h
    have hco := compress_coercive s hcoer μ
    have h1 := re_inner_le_of_opBound hT1b μ
    have h2 := re_inner_le_of_opBound hEb μ
    have hsplit : RCLike.re (inner ℂ μ (kerApply (compress s T0 + (compress s T1 - E)) μ)) =
        RCLike.re (inner ℂ μ (kerApply (compress s T0) μ)) + RCLike.re (inner ℂ μ (kerApply (compress s T1) μ)) -
          RCLike.re (inner ℂ μ (kerApply E μ)) := by
      rw [kerApply_add, kerApply_sub, inner_add_right, inner_sub_right, map_add, map_sub]
      ring
    have hFμ : kerApply (compress s T0 + (compress s T1 - E)) μ = uIn s (F f) := by
      rw [hμ, ← uIn_comp_eq s F _ hKf f, ← ContinuousLinearMap.comp_apply, hFr]
    have hge : 3 / 4 * γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (uIn s (F f))) := by
      rw [← hFμ, hsplit]
      have h2' : Kc' * ε * ‖μ‖ ^ 2 ≤ γ / 8 * ‖μ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      have a1 := (abs_le.1 h1).1
      have a2 := (abs_le.1 h2).2
      nlinarith
    rw [hμ, norm_uIn_sq, inner_uIn] at hge
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have hre : RCLike.re ((N : ℂ) * ∑ k : s, ntr ((f k.1.1).conjTranspose * F f k.1.1)) =
        N * (∑ k : s, ntr ((f k.1.1).conjTranspose * F f k.1.1)).re := by
      rw [RCLike.re_eq_complex_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [hre] at hge
    have : N * (3 / 4 * γ * ∑ k : s, hs2 (f k.1.1)) ≤ N * (∑ k : s, ntr ((f k.1.1).conjTranspose * F f k.1.1)).re := by
      linarith
    exact le_of_mul_le_mul_left this hN

end WalkFamilies
end CoreLean

end

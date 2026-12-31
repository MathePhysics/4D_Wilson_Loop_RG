module

public import CoreLean.WilsonLoop.Core.GaugeVertexSources

/-!
# The bound of the first gauge form after the remainder operator

The response of Core, `lem:collar-response`, contains the term `𝒞Δ'_πc̃`. By `eq:base-current` the current of
the pair is `J = D^*K + p`, and `Δ'_π` is linear in `J`. The bound below has one weight for `K` and `p` and one
for the form to which `Δ'_π` is applied. The Hölder norm of `K` is multiplied by the Hölder norm of the gauge
function only, and all other terms contain the values of `K` and `p`.

## Main statements

* `CoreLean.WilsonLoop.dirichletDeltaPi_congr`: `Δ'_π` reads the current on the bonds with an end in `Ω₁` only.
* `CoreLean.WilsonLoop.HasBaseOperators.holder_landauDivergencePsi_le`: the function in the divergence form of
  `Δ'_π`.
* `CoreLean.WilsonLoop.HasBaseOperators.remainder_firstForm_le`: the bound of `𝒞Δ'_π`.

## References

* Core, `lem:collar-response`, `eq:base-current`, `eq:first-form-terms`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages WalkLocal SFBounds SequenceOperators BlockFormDirichlet PairConcrete
  RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {L : ℕ} {C : BaseConstants N L}
  {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
  {X J : Form1 N (SequenceAverages.N0 S)} {α₁ β γ : ℝ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- The rates of two weights add up in their product. -/
theorem landauWeightOfRate_mul {κ₁ κ₂ : ℝ} {w₁ w₂ : Bp S → ℝ} (hw₁ : landauWeightOfRate κ₁ w₁)
    (hw₂ : landauWeightOfRate κ₂ w₂) : landauWeightOfRate (κ₁ + κ₂) (fun y ↦ w₁ y * w₂ y) := by
  refine ⟨fun y ↦ mul_pos (hw₁.1 y) (hw₂.1 y), fun y z ↦ ?_⟩
  refine (mul_le_mul (hw₁.2 y z) (hw₂.2 y z) (hw₂.1 y).le
    (mul_nonneg (Real.exp_pos _).le (hw₁.1 z).le)).trans_eq ?_
  rw [add_mul, Real.exp_add]
  ring

/-- **`Δ'_π` reads the current on the bonds with an end in `Ω₁` only.** The gauge function of a form vanishes at
the sites which are not in `Ω₁`, by `Q'λ = 0`, and the gauge defect on a bond contains the values of the gauge
function at its ends in every term. -/
theorem dirichletDeltaPi_congr (h : HasResponseOperators hG ΩD V J)
    {J₁ J₂ : Form1 N (SequenceAverages.N0 S)}
    (hJ : ∀ μ x, (μ, x) ∈ supportInteriorBonds S → J₁ μ x = J₂ μ x) :
    dirichletDeltaPi S hG
        (⟨fun _ ↦ True, logM, V, J₁, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) =
      dirichletDeltaPi S hG
        (⟨fun _ ↦ True, logM, V, J₂, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S), Λ =
    dirichletGaugeFunction S hG
      (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) := ⟨_, rfl⟩
  have hΛ₀ : ∀ B x, x ∉ S.toDomSeq.Ω 1 → Λ B x = 0 := fun B x hx ↦ by
    rw [hΛ]
    exact Gp_RsD_apply_eq_zero h (Ds1L (aC S) V B) (x := x) hx
  have hdefect : ∀ (B B' : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)),
      (μ, x) ∉ supportInteriorBonds S → (defect1 V (Λ B) B' + defect3 (aC S) V (Λ B) (Λ B')) μ x = 0 :=
    fun B B' μ x hb ↦ by
      have h₁ : Λ B x = 0 := hΛ₀ B x fun hx ↦ hb (Or.inl hx)
      have h₂ : Λ B (x + unit _ μ) = 0 := hΛ₀ B _ fun hx ↦ hb (Or.inr hx)
      change (Complex.I • brk (Λ B x) (B' μ x) - Complex.I • brk (B' μ x) (Ad (V μ x) (Λ B (x + unit _ μ)))) +
        -(Complex.I • brk (Λ B x) (D0 (aC S) V (Λ B') μ x)) = 0
      rw [h₁, h₂]
      simp [brk, Ad]
  have hpair : ∀ B B' : Form1 N (SequenceAverages.N0 S),
      ConcretePairing.pairForm1 (aC S) (defect1 V (Λ B) B' + defect3 (aC S) V (Λ B) (Λ B')) J₁ =
        ConcretePairing.pairForm1 (aC S) (defect1 V (Λ B) B' + defect3 (aC S) V (Λ B) (Λ B')) J₂ :=
    fun B B' ↦ by
      rw [← sub_eq_zero, ← map_sub, ConcretePairing.pairForm1_apply']
      refine Finset.sum_eq_zero fun μ _ ↦ ConcretePairing.wpair_eq_zero_of_disjoint fun x hx ↦ ?_
      have hb : (μ, x) ∈ supportInteriorBonds S := by
        by_contra hb
        exact hx (hdefect B B' μ x hb)
      exact sub_eq_zero.2 (hJ μ x hb)
  have hbeta : betaPiFor S (⟨fun _ ↦ True, logM, V, J₁, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) Λ =
      betaPiFor S (⟨fun _ ↦ True, logM, V, J₂, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) Λ :=
    LinearMap.ext₂ fun B B' ↦ hpair B B'
  have h₁ : dirichletDeltaPi S hG
      (⟨fun _ ↦ True, logM, V, J₁, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) =
      deltaPiFor S (⟨fun _ ↦ True, logM, V, J₁, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) Λ := by
    rw [hΛ]; rfl
  have h₂ : dirichletDeltaPi S hG
      (⟨fun _ ↦ True, logM, V, J₂, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) =
      deltaPiFor S (⟨fun _ ↦ True, logM, V, J₂, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) Λ := by
    rw [hΛ]; rfl
  rw [h₁, h₂]
  unfold deltaPiFor
  rw [hbeta]

/-- The constant of the bound of the function in the divergence form of `Δ'_π`. -/
def firstFormConstant (S : SeqDom) (r B₀ Bβ : ℝ) : ℝ :=
  2 * (1 + 4 * retainedHolderNeighbourConstant S r * retainedGlobalBoundConstant S r B₀) *
    (retainedGlobalSourceHolderConstant S r B₀ Bβ +
      retainedHolderNeighbourConstant S r * retainedGlobalBoundConstant S r B₀)

/-- **The function in the divergence form of `Δ'_π`** for a current `J = D^*K + p`: its local Hölder norm is at
most a multiple of a common bound of the function and of the one-form of the vertex. -/
theorem HasBaseOperators.holder_landauDivergencePsi_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hU : LatticeKappa.IsGField G U) (hβ : 0 < β) (hβ₁ : β < 1) {w : Bp S → ℝ}
    (hw : landauWeightOfRate (C.P.rate / 8) w)
    (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    {K : Form2 N (SequenceAverages.N0 S)} {p A J' : Form1 N (SequenceAverages.N0 S)}
    {l : Form0 N (SequenceAverages.N0 S)}
    (hl : l = dirichletGaugeFunction S hG
      (⟨fun _ ↦ True, logM, V, J', 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) A) {M : ℝ}
    (hk : ∀ μ z, kV (aC S) V A l K 0 p μ z ∈ G.lieC)
    (h₁ : landauValueNorm w (-3) (kV (aC S) V A l K 0 p) ≤ M)
    (h₀ : landauValueNorm w (-4) (fun _ : Unit ↦ piF0 hG (S.ef ⁻¹' ΩD) (k0V (aC S) V A l K 0 p)) ≤ M) :
    landauLocalHolderNorm V w β (-2) (fun _ : Unit ↦ landauDivergencePsi hG
        (⟨fun _ ↦ True, logM, V, J', 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) K 0 p A) ≤
      firstFormConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) * M := by
  obtain ⟨hBβ, -, hsrc⟩ := h.sources hU hβ hβ₁ hw
  have hdiv := h.holder_RsD_Gp_Ds1_le hU hβ hβ₁ hw hk
  rw [← hV] at hsrc hdiv
  obtain ⟨EL, hEL⟩ : ∃ t : ℝ, t = retainedHolderNeighbourConstant S C.P.rate := ⟨_, rfl⟩
  obtain ⟨Bg, hBg⟩ : ∃ t : ℝ, t = retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N) := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ t : ℝ, t = retainedGlobalSourceHolderConstant S C.P.rate (C.P.coefficient N)
    (C.P.B_G_holder β) := ⟨_, rfl⟩
  have hB₀ := C.coefficient_nonneg
  have hEL₀ : 0 ≤ EL := by rw [hEL]; unfold retainedHolderNeighbourConstant; positivity
  have hBg₀ : 0 ≤ Bg := by
    rw [hBg]; unfold retainedGlobalBoundConstant Summation.ContSeq.c1; positivity
  have hBs₀ : 0 ≤ Bs := by
    rw [hBs]
    unfold retainedGlobalSourceHolderConstant retainedGlobalBoundConstant retainedHolderNeighbourConstant
      Summation.ContSeq.c1
    positivity
  unfold firstFormConstant
  rw [← hEL, ← hBg, ← hBs] at hsrc hdiv ⊢
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have hproj : ∀ f : Form0 N (SequenceAverages.N0 S), piF0 hG (S.ef ⁻¹' ΩD) f = f → ∀ x, f x ∈ G.lieC :=
    fun f hf x ↦ by
      have h₂ := QLieC.piF0_mem hG (S.ef ⁻¹' ΩD) f x
      rwa [hf] at h₂
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Form0 N (SequenceAverages.N0 S), k₀ = k0V (aC S) V A l K 0 p := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : Form1 N (SequenceAverages.N0 S), k₁ = kV (aC S) V A l K 0 p := ⟨_, rfl⟩
  rw [← hk₀] at h₀
  rw [← hk₁] at h₁ hdiv
  -- the part of the function `k₀`
  obtain ⟨F, hF⟩ : ∃ F : Form0 N (SequenceAverages.N0 S),
    F = Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) k₀ := ⟨_, rfl⟩
  have hFs : piF0 hG (S.ef ⁻¹' ΩD) F = F := by
    rw [hF]; exact (Gp_supp S hG V 1 (S.ef ⁻¹' ΩD) (fun _ ↦ True) logM k₀).1
  have hFn : landauLocalHolderNorm V w β (-2) (fun _ : Unit ↦ F) ≤ 4 * EL * Bg * M := by
    have hidem : piF0 hG (S.ef ⁻¹' ΩD) (piF0 hG (S.ef ⁻¹' ΩD) k₀) = piF0 hG (S.ef ⁻¹' ΩD) k₀ :=
      piF0_idem hG (S.ef ⁻¹' ΩD) k₀
    have h₂ := (hsrc.scalar (piF0 hG (S.ef ⁻¹' ΩD) k₀) (hproj _ hidem)).2.1
    have h₃ : Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (piF0 hG (S.ef ⁻¹' ΩD) k₀) = F := by
      rw [hF]; exact (Gp_supp S hG V 1 (S.ef ⁻¹' ΩD) (fun _ ↦ True) logM k₀).2
    rw [h₃] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
  have hFv : landauValueNorm w (-2) (fun _ : Unit ↦ F) ≤ 4 * EL * Bg * M := by
    refine landauValueNorm_le w (-2) _ fun i x ↦ (le_trans (le_of_eq ?_)
      (value_le_landauLocalHolderNorm V hw.1 β (fun _ : Unit ↦ F) i x)).trans hFn
    norm_num [Real.rpow_two]
  have hP := (hsrc.scalar F (hproj F hFs)).1.trans (mul_le_mul_of_nonneg_left hFv (by positivity))
  have hR : RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) F =
      fun x ↦ F x - PsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) F x := by
    funext x
    change piF0 hG (S.ef ⁻¹' ΩD) F x - _ = _
    rw [hFs]
    rfl
  have hRF : landauLocalHolderNorm V w β (-2)
      (fun _ : Unit ↦ RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) F) ≤
      (1 + 4 * EL * Bg) * (4 * EL * Bg * M) := by
    rw [hR]
    refine (landauLocalHolderNorm_sub_le V hw.1 β (fun _ : Unit ↦ F)
      (fun _ : Unit ↦ PsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) F)).trans ?_
    linarith only [hFn, hP]
  -- the part of the one-form `k₁`
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : Form0 N (SequenceAverages.N0 S), F₁ =
    RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD)
      (Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) (Ds1 (aC S) V k₁)) := ⟨_, rfl⟩
  rw [← hF₁] at hdiv
  have hF₁n := hdiv.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have hpsi : landauDivergencePsi hG
      (⟨fun _ ↦ True, logM, V, J', 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) K 0 p A =
      (1 / 2 : ℂ) • fun x ↦ RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) F x + F₁ x := by
    have hbrk : (fun x ↦ brk ((0 : Form0 N (SequenceAverages.N0 S)) x) (l x)) = 0 := by
      funext x; simp [brk]
    unfold landauDivergencePsi
    dsimp only
    rw [← hl, hbrk, map_zero]
    simp only [smul_zero, zero_add]
    rw [map_add, map_add, hF, hF₁, hk₀, hk₁]
    rfl
  have hsmul := landauLocalHolderNorm_smul V w β (-2) (1 / 2 : ℂ)
    (fun _ : Unit ↦ fun x ↦ RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) F x + F₁ x)
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hadd := landauLocalHolderNorm_add_le V hw.1 β
    (fun _ : Unit ↦ RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) F) (fun _ : Unit ↦ F₁)
  rw [hhalf] at hsmul
  rw [hpsi]
  refine (le_of_eq hsmul).trans ?_
  calc _ ≤ 1 / 2 * ((1 + 4 * EL * Bg) * (4 * EL * Bg * M) + 4 * (1 + 4 * EL * Bg) * Bs * M) :=
        mul_le_mul_of_nonneg_left (hadd.trans (add_le_add hRF hF₁n)) (by norm_num)
    _ = _ := by ring

/-- **The bound of `𝒞Δ'_π`** (Core, `lem:collar-response`, the form `Δ'_π`), for a form `A` and a
current `J` with `J = D^*K + p` on the bonds with an end in `Ω₁`: with a weight `w₁` for `K` and `p` and a weight `w₂` for `A`, in the weight `w₁w₂`. The Hölder norm of
`K` occurs with the Hölder norm of the gauge function of `A` only. -/
theorem HasBaseOperators.remainder_firstForm_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hU : LatticeKappa.IsGField G U) (hβ : 0 < β) (hβ₁ : β < 1) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hκ : κ₁ + κ₂ ≤ C.θ / 2) {w₁ w₂ : Bp S → ℝ} (hw₁ : landauWeightOfRate κ₁ w₁)
    (hw₂ : landauWeightOfRate κ₂ w₂) (hV : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    {K : Form2 N (SequenceAverages.N0 S)} {p A : Form1 N (SequenceAverages.N0 S)}
    (hanti : ∀ μ ν z, K ν μ z = -K μ ν z) (hKLie : ∀ μ ν z, K μ ν z ∈ G.lieC)
    (hpLie : ∀ μ z, p μ z ∈ G.lieC) (hA : ∀ μ z, A μ z ∈ G.lieC)
    (hJ : ∀ μ x, (μ, x) ∈ supportInteriorBonds S → J μ x = landauDivergenceCurrent V K 0 p μ x) {l : Form0 N (SequenceAverages.N0 S)}
    (hl : l = dirichletGaugeFunction S hG
      (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) A) {m : ℝ} (hm : 0 ≤ m)
    (hK : landauValueNorm w₁ (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) ≤ m)
    (hp : landauValueNorm w₁ (-3) p ≤ m) :
    retainedDivergenceOperatorResponseNorm V (fun y ↦ w₁ y * w₂ y) β (responseRemainder hG ΩD V J
        (dirichletDeltaPi S hG
          (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) A)) ≤
      2 * C.Bd * (1 + C.Bd * retainedAverageWeightLoss S C.P.rate) *
        (4 * landauLocalHolderNorm V w₁ β (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) *
            landauLocalHolderNorm V w₂ β 0 (fun _ : Unit ↦ l) +
          (firstFormConstant S C.P.rate (C.P.coefficient N) (C.P.B_G_holder β) + 1) *
            (vertexConstant S C.P.rate (C.P.coefficient N) * Real.exp (6 * κ₁) * m *
              landauFieldNorm V w₂ A)) := by
  obtain ⟨J', hJ'⟩ : ∃ J' : Form1 N (SequenceAverages.N0 S), J' = landauDivergenceCurrent V K 0 p := ⟨_, rfl⟩
  have hresp := h.response
  rw [← hV] at hresp
  rw [dirichletDeltaPi_congr hresp (J₁ := J) (J₂ := J') (by rw [hJ']; exact hJ)]
  have hl' : l = dirichletGaugeFunction S hG
      (⟨fun _ ↦ True, logM, V, J', 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) A := by rw [hl]; rfl
  obtain ⟨α₀, a, hc⟩ := h.chart
  have hprop := hc.propagator (1 / 2) (by norm_num) (by norm_num)
  have hcomplex := hc.complex
  have havg := hc.scalarAverage
  have hinv := hprop.invertible
  have hrem := h.remainder_le (add_nonneg hκ₁ hκ₂) hκ (landauWeightOfRate_mul hw₁ hw₂)
  have hrate := C.rate_pos
  have hθ := C.θ_le
  have hw₂' : landauWeightOfRate (C.P.rate / 8) w₂ :=
    WalkFamilies.weight_rate_mono (by linarith only [hκ, hκ₁, hθ, hrate]) hw₂
  have hw' : landauWeightOfRate (C.P.rate / 8) (fun y ↦ w₁ y * w₂ y) :=
    WalkFamilies.weight_rate_mono (by linarith only [hκ, hθ, hrate]) (landauWeightOfRate_mul hw₁ hw₂)
  rw [← hV] at hcomplex havg hinv hrem
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  -- the values of the vertex in the product of the weights
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = landauFieldNorm V w₂ A := ⟨_, rfl⟩
  have hn₀ : 0 ≤ n := by rw [hn]; exact landauFieldNorm_nonneg V w₂ (fun y ↦ (hw₂.1 y).le) A
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = vertexConstant S C.P.rate (C.P.coefficient N) * Real.exp (6 * κ₁) * m * n :=
    ⟨_, rfl⟩
  have hvertex := fun x ↦ by
    have hx : 0 < landauSiteWeight w₁ x := hw₁.1 _
    have hE₁ : 1 ≤ Real.exp (6 * κ₁) := Real.one_le_exp (by positivity)
    exact h.vertex_local_le hw₂' hA hKLie hpLie (m := Real.exp (6 * κ₁) * m / landauSiteWeight w₁ x)
      (by positivity) (x := x) (fun μ ν z hz ↦ by
        have h₁ := (landau_near_weight_spacing hκ₁ hc.size w₁ hw₁ x z hz).1
        have h₂ := (landauValue_sample_le w₁ (-2) (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) (μ, ν) z).trans hK
        rw [show -(-2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc] at h₂
        rw [le_div_iff₀ hx, mul_comm]
        have h₃ : 0 ≤ vectorBlockSpacing S z ^ 2 * ‖K μ ν z‖ := by positivity
        calc _ ≤ Real.exp (6 * κ₁) * landauSiteWeight w₁ z * (vectorBlockSpacing S z ^ 2 * ‖K μ ν z‖) :=
              mul_le_mul_of_nonneg_right h₁ h₃
          _ = Real.exp (6 * κ₁) * (landauSiteWeight w₁ z * (vectorBlockSpacing S z ^ 2 * ‖K μ ν z‖)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
      (fun μ ↦ by
        have h₂ := (landauValue_sample_le w₁ (-3) p μ x).trans hp
        rw [show -(-3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc] at h₂
        rw [le_div_iff₀ hx, mul_comm]
        exact h₂.trans (le_mul_of_one_le_left hm hE₁)) hV hl
  have hscale : ∀ (x : Site (SequenceAverages.N0 S)) (t : ℝ),
      landauSiteWeight w₂ x * t ≤ vertexConstant S C.P.rate (C.P.coefficient N) *
        (Real.exp (6 * κ₁) * m / landauSiteWeight w₁ x) * landauFieldNorm V w₂ A →
      landauSiteWeight (fun y ↦ w₁ y * w₂ y) x * t ≤ M := fun x t ht ↦ by
    have hx : 0 < landauSiteWeight w₁ x := hw₁.1 _
    have h₁ := mul_le_mul_of_nonneg_left ht hx.le
    have h₂ : landauSiteWeight w₁ x * (Real.exp (6 * κ₁) * m / landauSiteWeight w₁ x) = Real.exp (6 * κ₁) * m :=
      mul_div_cancel₀ _ hx.ne'
    change landauSiteWeight w₁ x * landauSiteWeight w₂ x * t ≤ M
    calc _ = landauSiteWeight w₁ x * (landauSiteWeight w₂ x * t) := by ring
      _ ≤ _ := h₁
      _ = vertexConstant S C.P.rate (C.P.coefficient N) *
            (landauSiteWeight w₁ x * (Real.exp (6 * κ₁) * m / landauSiteWeight w₁ x)) *
              landauFieldNorm V w₂ A := by ring
      _ = M := by rw [h₂, hM, hn]; ring
  have hv₁ : landauValueNorm (fun y ↦ w₁ y * w₂ y) (-3) (kV (aC S) V A l K 0 p) ≤ M := by
    refine landauValueNorm_le _ (-3) _ fun μ x ↦ ?_
    rw [show -(-3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc]
    exact hscale x _ (by rw [← mul_assoc]; exact (hvertex x).1 μ)
  have hv₀ : landauValueNorm (fun y ↦ w₁ y * w₂ y) (-4)
      (fun _ : Unit ↦ piF0 hG (S.ef ⁻¹' ΩD) (k0V (aC S) V A l K 0 p)) ≤ M := by
    refine landauValueNorm_le _ (-4) _ fun μ x ↦ ?_
    rw [show -(-4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc]
    exact hscale x _ (by rw [← mul_assoc]; exact (hvertex x).2.1)
  have hv₂ : landauValueNorm (fun y ↦ w₁ y * w₂ y) (-3)
      ((1 / 2 : ℂ) • mTilde (aC S) V K 0 p J' l) ≤ M := by
    have hM₀ : 0 ≤ M := by
      rw [hM]
      have := vertexConstant_nonneg S (r := C.P.rate) C.coefficient_nonneg
      positivity
    refine landauValueNorm_le _ (-3) _ fun μ x ↦ ?_
    rw [show -(-3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_assoc]
    have h₁ := hscale x (vectorBlockSpacing S x ^ 3 * ‖mTilde (aC S) V K 0 p J' l μ x‖)
      (by rw [← mul_assoc, hJ']; exact (hvertex x).2.2 μ)
    have h₂ : ‖((1 / 2 : ℂ) • mTilde (aC S) V K 0 p J' l) μ x‖ = 1 / 2 * ‖mTilde (aC S) V K 0 p J' l μ x‖ := by
      change ‖(1 / 2 : ℂ) • mTilde (aC S) V K 0 p J' l μ x‖ = _
      rw [norm_smul]; norm_num
    rw [h₂]
    linarith only [h₁, hM₀]
  -- the gauge function has its values in the Lie algebra
  have hlLie : ∀ x, l x ∈ G.lieC := fun x ↦ by
    have h₁ := congrFun (dirichletGaugeFunction_supported hG
      (⟨fun _ ↦ True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : PairConcrete.Data S N) A) x
    rw [← hl] at h₁
    change (S.ef ⁻¹' ΩD).indicator (fun z ↦ piProj hG (l z)) x = l x at h₁
    by_cases hx : x ∈ S.ef ⁻¹' ΩD
    · rw [Set.indicator_of_mem hx] at h₁
      exact h₁ ▸ proj_mem hG (l x)
    · rw [Set.indicator_of_notMem hx] at h₁
      exact h₁ ▸ h0
  have hkLie := (retained_landau_weak_sources_mem_lieC (S := S) hG V hcomplex A l K 0 p hA hlLie hKLie
    (fun _ ↦ h0) hpLie).2
  have hψ := h.holder_landauDivergencePsi_le hU hβ hβ₁ hw' hV hl' hkLie hv₁ hv₀
  have hKs := landauLocalHolderNorm_commutator_le V hw₁.1 hw₂.1 hβ.le (-2) 0
    (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) l
  rw [add_zero] at hKs
  -- the divergence form
  have hdiv := (retained_divergence_first_correction_source (S := S) hG ΩD V K 0 p A (fun i j x ↦ hanti i j x)
    hKLie (fun _ ↦ h0) hinv.1 hinv.2.1 havg).2.2
  rw [← hJ', ← hl'] at hdiv
  rw [hdiv]
  refine (hrem _ _ _).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · unfold retainedDivergenceOperatorSourceNorm
    rw [← hn, ← hM]
    linarith only [hKs, hψ, hv₂]
  · have hBd : 0 ≤ C.Bd := zero_le_one.trans C.one_le_Bd
    have hE : 0 ≤ retainedAverageWeightLoss S C.P.rate := by unfold retainedAverageWeightLoss; positivity
    positivity

end CoreLean.WilsonLoop

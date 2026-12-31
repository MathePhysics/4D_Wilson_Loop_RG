module

public import CoreLean.WilsonLoop.Core.BaseSources
public import CoreLean.WilsonLoop.Core.BaseOperators

/-!
# The gauge function of a form in the Hölder norm of order zero

The form `Δ'_π` contains the gauge function `λ = G'RD^*A` of a form `A` in the Hölder norm of the order `0`. The
operator `G'` gains two powers of the spacing at each site, while the bound of `λ` which the proof of Core,
`lem:collar-response` uses is in the norm of `D^*A` of the order `-2`. The two missing powers of the spacing are
exchanged between the sites and the block about which the weights are taken; this costs a rate, since the spacing
grows at most exponentially in the weighted distance (Core, `lem:collar-geometry`(i)).

## Main statements

* `CoreLean.WilsonLoop.landauLocalHolderNorm_le_mul_of_weight_le`: a change of the weight and of the order.
* `CoreLean.WilsonLoop.HasBaseOperators.landauValueNorm_RsD_le`: the values of `Rf`.
* `CoreLean.WilsonLoop.HasBaseOperators.holder_gaugeFunction_le`: the bound of the gauge function.

## References

* Core, `lem:collar-response`, `eq:affine-gauge-function`, `lem:collar-geometry`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex SequenceAverages WalkLocal SFBounds SequenceOperators BlockFormDirichlet PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {L : ℕ}
  {C : BaseConstants N L} {ΩD : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)} {X J : Form1 N (SequenceAverages.N0 S)}
  {α₁ β γ : ℝ} {w w' : WalkLocal.Bp S → ℝ}

local notation "logM" => (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))

/-- **A change of the weight and of the order** of the local Hölder norm. -/
theorem landauLocalHolderNorm_le_mul_of_weight_le {ι : Type} [Finite ι] (V : Config N (SequenceAverages.N0 S))
    (hw : ∀ y, 0 < w y) (hw' : ∀ y, 0 ≤ w' y) (β σ σ' : ℝ) {c : ℝ}
    (hc : ∀ y, w' y * (SequenceAverages.a0 S * aB S y) ^ (-σ') ≤
      c * (w y * (SequenceAverages.a0 S * aB S y) ^ (-σ)))
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    landauLocalHolderNorm V w' β σ' f ≤ c * landauLocalHolderNorm V w β σ f := by
  choose A H hA hH htot hval hinc using fun y ↦ local_box_envelopes V w hw β σ f y
  refine retained_local_holder_norm_le V w' hw' β σ' f A H _ hA hH hval hinc fun y ↦ ?_
  have ha : 0 < SequenceAverages.a0 S * aB S y := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have hs : (SequenceAverages.a0 S * aB S y) ^ (-σ) * (SequenceAverages.a0 S * aB S y) ^ σ = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  have hp : 0 < (SequenceAverages.a0 S * aB S y) ^ (-σ) := Real.rpow_pos_of_pos ha _
  have hc₀ : 0 ≤ c := nonneg_of_mul_nonneg_left
    ((mul_nonneg (hw' y) (Real.rpow_nonneg ha.le _)).trans (hc y)) (mul_pos (hw y) hp)
  calc w' y * (SequenceAverages.a0 S * aB S y) ^ (-σ') * (A y + H y)
      ≤ c * (w y * (SequenceAverages.a0 S * aB S y) ^ (-σ)) * (A y + H y) :=
        mul_le_mul_of_nonneg_right (hc y) (add_nonneg (hA y) (hH y))
    _ = c * ((SequenceAverages.a0 S * aB S y) ^ (-σ) * (w y * (A y + H y))) := by ring
    _ ≤ c * ((SequenceAverages.a0 S * aB S y) ^ (-σ) *
          ((SequenceAverages.a0 S * aB S y) ^ σ * landauLocalHolderNorm V w β σ f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htot y) hp.le) hc₀
    _ = c * ((SequenceAverages.a0 S * aB S y) ^ (-σ) * (SequenceAverages.a0 S * aB S y) ^ σ *
          landauLocalHolderNorm V w β σ f) := by ring
    _ = _ := by rw [hs, one_mul]

/-- **The values of `Rf`** in the norm of the order `-2`: `R = 1 - P`, and `P` is bounded. -/
theorem HasBaseOperators.landauValueNorm_RsD_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hU : LatticeKappa.IsGField G U) (hβ : 0 < β) (hβ₁ : β < 1) (hw : landauWeightOfRate (C.P.rate / 8) w)
    {f : Form0 N (SequenceAverages.N0 S)} (hf : ∀ x, f x ∈ G.lieC) :
    landauValueNorm w (-2) (fun _ : Unit ↦ RsD S hG (fun _ ↦ True) logM
        (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) 1 (S.ef ⁻¹' ΩD) f) ≤
      (1 + 4 * retainedHolderNeighbourConstant S C.P.rate *
        retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) *
        landauValueNorm w (-2) (fun _ : Unit ↦ f) := by
  obtain ⟨-, -, hsrc⟩ := h.sources hU hβ hβ₁ hw
  obtain ⟨V, hVdef⟩ : ∃ V : Config N (SequenceAverages.N0 S),
    V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X) := ⟨_, rfl⟩
  rw [← hVdef] at hsrc ⊢
  have hP := (hsrc.scalar f hf).1
  refine landauValueNorm_le w (-2) _ fun i x ↦ ?_
  have h₁ := value_le_landauLocalHolderNorm V hw.1 β
    (fun _ : Unit ↦ PsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) f) i x
  have h₂ := landauValue_sample_le w (-2) (fun _ : Unit ↦ f) i x
  have h2 : vectorBlockSpacing S x ^ (-(-2 : ℝ)) = vectorBlockSpacing S x ^ 2 := by
    rw [neg_neg, Real.rpow_two]
  rw [h2] at h₂ ⊢
  have hc : 0 ≤ landauSiteWeight w x * vectorBlockSpacing S x ^ 2 :=
    mul_nonneg (hw.1 _).le (sq_nonneg _)
  have hR : RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) f x =
      piF0 hG (S.ef ⁻¹' ΩD) f x - PsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) f x := rfl
  have hpi : ‖piF0 hG (S.ef ⁻¹' ΩD) f x‖ ≤ ‖f x‖ := by
    rw [piF0_eq_piFunOn]
    by_cases hx : x ∈ S.ef ⁻¹' ΩD
    · rw [piFunOn_apply_of_mem f hx, RelativeAverage.piProj_self hG (hf x)]
    · rw [piFunOn_apply_of_notMem f hx, norm_zero]; exact norm_nonneg _
  rw [hR]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc).trans ?_
  rw [mul_add, add_mul, one_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hpi hc).trans h₂) (h₁.trans hP)

/-- **The gauge function `λ = G'Rf` in the Hölder norm of the order `0`** (Core, `eq:affine-gauge-function`), for
the weights about a block `x₀`: if the spacings satisfy `b(y) ≤ Λe^{εd(y, z)}b(z)`, it is at most a multiple of
the norm of `f` of the order `-2`, with a rate which is smaller by `4ε`. -/
theorem HasBaseOperators.holder_gaugeFunction_le (h : HasBaseOperators hG C S ΩD U X J α₁ β γ)
    (hU : LatticeKappa.IsGField G U) (hβ : 0 < β) (hβ₁ : β < 1) {ε Λ κ : ℝ} (hε : 0 ≤ ε) (hκ : 0 ≤ κ)
    (hκε : κ + 4 * ε ≤ C.P.rate / 8)
    (hgrow : ∀ y z : Bp S, aB S y ≤ Λ * Real.exp (ε * dB S y z) * aB S z) (x₀ : Bp S)
    {f : Form0 N (SequenceAverages.N0 S)} (hf : ∀ x, f x ∈ G.lieC) :
    landauLocalHolderNorm (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
        (WalkFamilies.pfWeight S (κ + 4 * ε) x₀) β 0
        (fun _ : Unit ↦ Gp S hG (fun _ ↦ True) logM (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) 1
          (S.ef ⁻¹' ΩD) (RsD S hG (fun _ ↦ True) logM (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) 1
            (S.ef ⁻¹' ΩD) f)) ≤
      4 * retainedHolderNeighbourConstant S C.P.rate *
          retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N) *
        (1 + 4 * retainedHolderNeighbourConstant S C.P.rate *
          retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N)) * Λ ^ 4 *
        landauValueNorm (WalkFamilies.pfWeight S κ x₀) (-2) (fun _ : Unit ↦ f) := by
  have hrate : ∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ C.P.rate / 8 →
      landauWeightOfRate (C.P.rate / 8) (WalkFamilies.pfWeight S κ' x₀) := fun κ' h₀ h₁ ↦
    WalkFamilies.weight_rate_mono h₁ (WalkFamilies.pfWeight_rate h₀ x₀)
  obtain ⟨-, -, hsrc⟩ := h.sources hU hβ hβ₁ (hrate (κ + 2 * ε) (by positivity) (by linarith only [hκε, hε]))
  have hRf := h.landauValueNorm_RsD_le hU hβ hβ₁ (hrate κ hκ (by linarith only [hκε, hε])) hf
  obtain ⟨V, hVdef⟩ : ∃ V : Config N (SequenceAverages.N0 S),
    V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X) := ⟨_, rfl⟩
  rw [← hVdef] at hsrc hRf ⊢
  obtain ⟨g, hg⟩ : ∃ g : Form0 N (SequenceAverages.N0 S),
    g = RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) f := ⟨_, rfl⟩
  rw [← hg] at hRf ⊢
  have hgLie : ∀ x, g x ∈ G.lieC := fun x ↦ by
    have h₁ : piF0 hG (S.ef ⁻¹' ΩD) g = g := by
      rw [hg]
      change piF0 hG (S.ef ⁻¹' ΩD) (piF0 hG (S.ef ⁻¹' ΩD) f - PsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) f) =
        piF0 hG (S.ef ⁻¹' ΩD) f - PsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) f
      rw [map_sub, piF0_idem hG (S.ef ⁻¹' ΩD) f]
      congr 1
      exact (Gp_supp S hG V 1 (S.ef ⁻¹' ΩD) (fun _ ↦ True) logM _).1
    rw [← h₁]
    exact QLieC.piF0_mem hG (S.ef ⁻¹' ΩD) g x
  have hG' := (hsrc.scalar g hgLie).2.1
  obtain ⟨EL, hEL⟩ : ∃ t : ℝ, t = retainedHolderNeighbourConstant S C.P.rate := ⟨_, rfl⟩
  obtain ⟨Bg, hBg⟩ : ∃ t : ℝ, t = retainedGlobalBoundConstant S C.P.rate (C.P.coefficient N) := ⟨_, rfl⟩
  have hB₀ := C.coefficient_nonneg
  have hEL₀ : 0 ≤ EL := by rw [hEL]; unfold retainedHolderNeighbourConstant; positivity
  have hBg₀ : 0 ≤ Bg := by
    rw [hBg]; unfold retainedGlobalBoundConstant Summation.ContSeq.c1; positivity
  rw [← hEL, ← hBg] at hG' hRf ⊢
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = SequenceAverages.a0 S * aB S x₀ := ⟨_, rfl⟩
  have hb₀p : 0 < b₀ := by rw [hb₀]; exact mul_pos (SequenceAverages.a0_pos S) (aB_pos S x₀)
  -- the weights with the powers of the spacing
  have hpf : ∀ (κ₁ κ₂ : ℝ) (y : Bp S), WalkFamilies.pfWeight S (κ₁ + 2 * κ₂) x₀ y *
      Real.exp (κ₂ * dB S y x₀) ^ 2 = WalkFamilies.pfWeight S κ₁ x₀ y := fun κ₁ κ₂ y ↦ by
    unfold WalkFamilies.pfWeight
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hup : ∀ y : Bp S, (SequenceAverages.a0 S * aB S y) ^ 2 ≤
      Λ ^ 2 * Real.exp (ε * dB S y x₀) ^ 2 * b₀ ^ 2 := fun y ↦ by
    have h₁ := mul_le_mul_of_nonneg_left (hgrow y x₀) (SequenceAverages.a0_pos S).le
    refine (pow_le_pow_left₀ (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le h₁ 2).trans_eq ?_
    rw [hb₀]; ring
  have hdown : ∀ y : Bp S, b₀ ^ 2 ≤
      Λ ^ 2 * Real.exp (ε * dB S y x₀) ^ 2 * (SequenceAverages.a0 S * aB S y) ^ 2 := fun y ↦ by
    have h₁ := mul_le_mul_of_nonneg_left (hgrow x₀ y) (SequenceAverages.a0_pos S).le
    have h₂ : dB S x₀ y = dB S y x₀ := S.dF_comm _ _
    rw [h₂] at h₁
    rw [hb₀]
    refine (pow_le_pow_left₀ (mul_pos (SequenceAverages.a0_pos S) (aB_pos S x₀)).le h₁ 2).trans_eq ?_
    ring
  -- the source in the order `-4`
  have h₄ : landauValueNorm (WalkFamilies.pfWeight S (κ + 2 * ε) x₀) (-4) (fun _ : Unit ↦ g) ≤
      Λ ^ 2 * b₀ ^ 2 * landauValueNorm (WalkFamilies.pfWeight S κ x₀) (-2) (fun _ : Unit ↦ g) := by
    refine landauValueNorm_le _ (-4) _ fun i x ↦ ?_
    have h₁ := landauValue_sample_le (WalkFamilies.pfWeight S κ x₀) (-2) (fun _ : Unit ↦ g) i x
    obtain ⟨y, hy⟩ : ∃ y : Bp S, y = ⟨SmallFieldBlocks.bc S.toDomSeq x, SFBounds.bc_mem_detB S x⟩ := ⟨_, rfl⟩
    have hsc : S.toDomSeq.sc y.1 = S.toDomSeq.sc x := by rw [hy]; exact SmallFieldBlocks.sc_bc S.toDomSeq x
    have hay : vectorBlockSpacing S x = SequenceAverages.a0 S * aB S y := by
      unfold aB vectorBlockSpacing; rw [hsc]
    have hwy : ∀ v : Bp S → ℝ, landauSiteWeight v x = v y := fun v ↦ by unfold landauSiteWeight; rw [hy]
    rw [hwy, hay, neg_neg, Real.rpow_two] at h₁
    have h4 : (SequenceAverages.a0 S * aB S y) ^ (-(-4 : ℝ)) = (SequenceAverages.a0 S * aB S y) ^ 4 := by
      rw [neg_neg]; exact_mod_cast Real.rpow_natCast (SequenceAverages.a0 S * aB S y) 4
    rw [hwy, hay, h4]
    have hp : 0 ≤ WalkFamilies.pfWeight S (κ + 2 * ε) x₀ y := (Real.exp_pos _).le
    calc WalkFamilies.pfWeight S (κ + 2 * ε) x₀ y * (SequenceAverages.a0 S * aB S y) ^ 4 * ‖g x‖
        = WalkFamilies.pfWeight S (κ + 2 * ε) x₀ y * (SequenceAverages.a0 S * aB S y) ^ 2 *
            ((SequenceAverages.a0 S * aB S y) ^ 2 * ‖g x‖) := by ring
      _ ≤ WalkFamilies.pfWeight S (κ + 2 * ε) x₀ y * (Λ ^ 2 * Real.exp (ε * dB S y x₀) ^ 2 * b₀ ^ 2) *
            ((SequenceAverages.a0 S * aB S y) ^ 2 * ‖g x‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hup y) hp)
            (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      _ = Λ ^ 2 * b₀ ^ 2 * (WalkFamilies.pfWeight S (κ + 2 * ε) x₀ y * Real.exp (ε * dB S y x₀) ^ 2 *
            (SequenceAverages.a0 S * aB S y) ^ 2 * ‖g x‖) := by ring
      _ ≤ _ := by
          rw [hpf κ ε y]
          exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  -- the result in the order `0`
  have h₀ := landauLocalHolderNorm_le_mul_of_weight_le V (w := WalkFamilies.pfWeight S (κ + 2 * ε) x₀)
    (w' := WalkFamilies.pfWeight S (κ + 4 * ε) x₀) (fun _ ↦ Real.exp_pos _) (fun _ ↦ (Real.exp_pos _).le)
    β (-2) 0 (c := Λ ^ 2 * (b₀ ^ 2)⁻¹)
    (fun y ↦ by
      rw [neg_zero, Real.rpow_zero, mul_one, neg_neg, Real.rpow_two]
      have h₁ : WalkFamilies.pfWeight S (κ + 4 * ε) x₀ y * Real.exp (ε * dB S y x₀) ^ 2 =
          WalkFamilies.pfWeight S (κ + 2 * ε) x₀ y := by
        rw [← hpf (κ + 2 * ε) ε y]; congr 2; ring
      have hp : 0 ≤ WalkFamilies.pfWeight S (κ + 4 * ε) x₀ y := (Real.exp_pos _).le
      rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb₀p 2), ← h₁]
      refine (mul_le_mul_of_nonneg_left (hdown y) hp).trans_eq ?_
      ring)
    (fun _ : Unit ↦ Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD) g)
  refine h₀.trans ?_
  have h₅ := hG'.trans (mul_le_mul_of_nonneg_left (h₄.trans (mul_le_mul_of_nonneg_left hRf (by positivity)))
    (by positivity : 0 ≤ 4 * EL * Bg))
  refine (mul_le_mul_of_nonneg_left h₅ (by positivity)).trans_eq ?_
  field_simp

end CoreLean.WilsonLoop

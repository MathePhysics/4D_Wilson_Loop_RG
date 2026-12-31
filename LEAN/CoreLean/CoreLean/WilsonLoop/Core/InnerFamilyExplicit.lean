module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ChainMembership
public import CoreLean.WilsonLoop.Core.ExplicitRestrict
public import CoreLean.WilsonLoop.Core.GluedFamilyPair

/-!
# The explicit conditions on the inner domain

Core `prop:membership-chain`, sites (b) and (c). The argument and the base are
the same real field. Both pairs use the layers of the domain being tested, while
the comparison uses the units of the localised sequence of the label.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports
  LatticePaths LatticeKappa Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}
  {e R : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
  {hD₀ : C.eM ≤ C.mT} {R₀ : ℕ} [NeZero R₀]
  {D₀ : DomainSeq C.toScales C.eM hD₀ R₀}

/-- The three increases allowed by the single bound in `prop:membership-chain`(c). -/
private theorem innerExcessRoom {J A t d b r s : ℝ} (hJ : 1 ≤ J) (hA : 1 ≤ A)
    (ht : 0 ≤ t) (hb : b ≤ d) (hr : r ≤ A * s) (h : 20 * J * A * t ≤ (d - b) * r) :
    b * r + 20 * t ≤ d * r ∧ b * s + t ≤ d * s ∧ b * (r / J) + t ≤ d * (r / J) := by
  have hj := one_pos.trans_le hJ
  have ha := one_pos.trans_le hA
  have h₁ := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hJ hA)
    (by positivity : 0 ≤ 20 * t)
  have h₂ := mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ 20 * t)
  have h₃ := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ 20 * (t * J))
  refine ⟨by linarith only [h, h₁], ?_, ?_⟩
  · have h₄ : A * (20 * J * t) ≤ A * ((d - b) * s) := by
      linarith only [h, mul_le_mul_of_nonneg_left hr (sub_nonneg.2 hb)]
    linarith only [le_of_mul_le_mul_left h₄ ha, h₂, ht]
  · rw [← mul_div_assoc, ← mul_div_assoc, ← le_sub_iff_add_le', ← sub_div, le_div_iff₀ hj]
    linarith only [h, h₃, mul_nonneg ht hj.le]

/-- The inner clauses of `ZoneSetup.Inputs` for the real pair and its excess.
Use the factors `d` on the inner domain and `dZ` on the overlap. In each case
the available increase over the real factors `d₀` pays for the excess. -/
theorem ZoneSetup.innerOfExcess (P : ZoneSetup D₀ G) {X : Finset (Site C.size)}
    {d₀ d : ℕ → ℝ} {F₀ F : SecondEntryForms N C.size} {H : Form1 N C.size}
    {ρ : Site C.size → ℝ} {Cα : ℝ}
    (h : P.Holds X d₀ P.U 0 F₀)
    (hF : D.IsExcessOn P.lie X P.β P.U P.U P.U ρ H F)
    (hH : ∀ μ x, H μ x ∈ G.lieC)
    (hCJ : 1 ≤ P.CJ) (hCα : 1 ≤ Cα) (hα : ∀ i, P.ρ₀ i ≤ Cα * P.ρ₁ i)
    (hd : ∀ i, 0 ≤ d₀ i) (hle : ∀ i ≤ P.j, d₀ i ≤ d i) (hsm : ∀ i ≤ P.j, Real.sqrt N * (d₀ i * P.ρ₀ i) ≤ 1 / 512)
    (hlay : ∀ x ∈ X, ∀ i ≤ P.j, x ∈ layerOf P.Ω P.j X i →
      i ≤ D.toDomSeq.sc x ∧ C.spacing i / D.spacingAt x * ρ x ≤ 1 / 1024 ∧
      20 * P.CJ * Cα * (C.spacing i / D.spacingAt x * ρ x) ≤ (d i - d₀ i) * P.ρ₀ i) :
    P.Holds X d (expMul (C.spacing 0 : ℂ) H P.U) H (F₀ + F) := by
  have hX := D₀.ef_preimage_toTorus X
  have hU : IsGField G P.U := fun μ x ↦ by
    have hu := h.real_mem μ (x.cast D₀.size_eq_N0)
    rwa [Config.cast_apply_cast] at hu
  have hΩ : (fun i ↦ C.toTorus (P.Ω i)) 0 = Set.univ := by
    exact (congrArg C.toScales.toTorus P.zero).trans C.toScales.toTorus_univ
  have ha : ∀ i < P.j, C.toTorus (P.Ω (i + 1)) ⊆ C.toTorus (P.Ω i) :=
    fun i hi ↦ C.toScales.toTorus_mono (P.anti i hi)
  have hsite (y : Site (SequenceAverages.N0 D₀.toSeqDom)) :
      ∃ x : Site C.size, x.cast D₀.size_eq_N0 = y := Site.cast_surjective _ y
  have hρ {x} (hx : x ∈ X) : 0 ≤ ρ x :=
    (unitNorm_nonneg (D.spacingAt_pos x).le).trans (hF.unitNorm_le x hx)
  let ε (i : ℕ) (y : Site (SequenceAverages.N0 D₀.toSeqDom)) :=
    C.spacing i / D.spacingAt (y.cast D₀.size_eq_N0.symm) * max (ρ (y.cast D₀.size_eq_N0.symm)) 0
  have hε₀ (i y) : 0 ≤ ε i y :=
    mul_nonneg (div_pos (C.spacing_pos i) (D.spacingAt_pos _)).le (le_max_right _ _)
  have hεX {i : ℕ} {x : Site C.size} (hx : x ∈ X) :
      ε i (x.cast D₀.size_eq_N0) = C.spacing i / D.spacingAt x * ρ x := by
    unfold ε
    rw [Site.cast_cast_symm, max_eq_left (hρ hx)]
  have hscale {i : ℕ} {x : Site C.size} (hx : x ∈ X)
      (hy : InLayer D₀.toSeqDom (fun l ↦ C.toTorus (P.Ω l)) P.j i (x.cast D₀.size_eq_N0)) :=
    hlay x hx i hy.le ((D₀.inLayer_toTorus_iff hx).1 hy).2
  have hunit {i : ℕ} {x : Site C.size} (hx : x ∈ X)
      (hy : InLayer D₀.toSeqDom (fun l ↦ C.toTorus (P.Ω l)) P.j i (x.cast D₀.size_eq_N0)) :
      unitNorm P.U H (C.spacing i) x ≤ ε i (x.cast D₀.size_eq_N0) := by
    rw [hεX hx]
    exact (unitNorm_le_div_mul (C.spacing_pos i).le (D.spacingAt_pos x)
      (C.spacing_monotone (hscale hx hy).1)).trans
        (mul_le_mul_of_nonneg_left (hF.unitNorm_le x hx)
          (div_pos (C.spacing_pos i) (D.spacingAt_pos x)).le)
  have hsize {i : ℕ} {x : Site C.size} (hx : x ∈ X)
      (hy : InLayer D₀.toSeqDom (fun l ↦ C.toTorus (P.Ω l)) P.j i (x.cast D₀.size_eq_N0)) :
      F.IsOfSizeOn P.U X {x} i P.β (ε i (x.cast D₀.size_eq_N0)) := by
    have hi := (hscale hx hy).1
    have hq := div_pos (C.spacing_pos i) (D.spacingAt_pos x)
    refine ((hF.size_le x hx).of_scale_le hi (hρ hx) P.exponent.1).mono_const ?_
    rw [hεX hx]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hq.le
      ((div_le_one (D.spacingAt_pos x)).2 (C.spacing_monotone hi)) two_ne_zero) (hρ hx)
  have hadd {n : ℕ} (e : C.size = n) :
      (F₀ + F).cast e = F₀.cast e + F.cast e := by subst n; rfl
  have hψ : (F.cast D₀.size_eq_N0).ψ = 0 := by
    funext y
    obtain ⟨x, rfl⟩ := hsite y
    rw [SecondEntryForms.cast_ψ_apply_cast, hF.ψ_eq]
    rfl
  unfold ZoneSetup.Holds ZoneRep
  rw [hadd, SecondEntryForms.add_K, SecondEntryForms.add_ψ, SecondEntryForms.add_p, hψ, add_zero]
  refine h.add_excess (E₀ := fun i y ↦ 20 * ε i y) (E₁ := ε) (EJ := ε)
    P.lie (lt_trans (by decide : 4 < 8) P.size) hΩ (Set.Subset.refl _) P.exponent.1
    (fun i y ↦ mul_nonneg (by norm_num) (hε₀ i y)) hε₀
    (fun i ↦ mul_nonneg (hd i) (P.rad i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i m y hi hm hy
    have eq : i = m := le_antisymm
      (inLayer_le (S := D₀.toSeqDom) (g := P.j) (j := P.j)
        (Ω := fun l ↦ C.toTorus (P.Ω l)) (Ω' := fun l ↦ C.toTorus (P.Ω l)) le_rfl ha (fun _ _ ↦ Set.Subset.refl _) hi hm)
      (inLayer_le (S := D₀.toSeqDom) (g := P.j) (j := P.j)
        (Ω := fun l ↦ C.toTorus (P.Ω l)) (Ω' := fun l ↦ C.toTorus (P.Ω l)) le_rfl ha (fun _ _ ↦ Set.Subset.refl _) hm hi)
    subst m
    obtain ⟨x, rfl⟩ := hsite y
    have hx : x ∈ X := D₀.ef_cast_mem_toTorus_iff.1 hy
    rw [D₀.sp_toSeqDom, div_self (C.spacing_pos i).ne', one_mul, one_mul, one_mul]
    exact ⟨le_rfl, innerExcessRoom hCJ hCα (hε₀ i (x.cast D₀.size_eq_N0)) (hle _ hi.le) (hα i)
      (by rw [hεX hx]; exact (hscale hx hi).2.2)⟩
  · intro μ y _
    obtain ⟨x, rfl⟩ := hsite y
    rw [Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast, D₀.aC_toSeqDom]
    rfl
  · intro μ y
    obtain ⟨x, rfl⟩ := hsite y
    rw [Config.cast_apply_cast]
    refine mul_mem ?_ (P.complex (hU _ _))
    rw [mul_smul]
    exact expU_mem_complexified P.lie ((G.lieCSubmodule P.lie).smul_mem _ (hH _ _))
  · intro μ y _
    obtain ⟨x, rfl⟩ := hsite y
    rw [Form1.cast_apply_cast]
    exact hH _ _
  · intro i y hy μ ν hne hP
    obtain ⟨x, rfl⟩ := hsite y
    have hx := (plaqCorners_subset_iff.1 ((plaqIn_fineSet_cast_iff hX).1 hP)).1
    have hp := h.plaq_pair i _ hy μ ν hne hP
    rw [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom] at hp
    have hs : ε i (x.cast D₀.size_eq_N0) ≤ 1 / 1024 := by
      rw [hεX hx]
      exact (hscale hx hy).2.1
    rw [plaq_cast, plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom]
    have hq := hs_plaq_expMul_sub_plaq_le (A' := 0) (m := 0) (𝔡 := H)
      (ρ := 2 * ε i (x.cast D₀.size_eq_N0)) hU (C.spacing_monotone (Nat.zero_le i))
      (fun _ _ ↦ by rw [expMul_zero_left]) (fun _ _ ↦ by simp) (by norm_num)
      (mul_nonneg (hd i) (P.rad i)) (hsm i hy.le) (by linarith only [hs])
      (mul_le_mul_of_nonneg_left (hunit hx hy) (by norm_num)) hp
    rwa [← mul_assoc, show (10 : ℝ) * 2 = 20 by norm_num] at hq
  · intro i y hy μ hb
    obtain ⟨x, rfl⟩ := hsite y
    have hx := (mem_bondsIn.1 ((cast_mem_bondsOf_fineSet_iff hX).1 hb)).1
    rw [D₀.sp_toSeqDom, Form1.cast_apply_cast, Form1.cast_apply_cast, Pi.zero_apply,
      Pi.zero_apply, sub_zero]
    exact (mul_norm_le_unitNorm (C.spacing_pos i).le μ).trans (hunit hx hy)
  · intro i y hy μ ν hp
    obtain ⟨x, rfl⟩ := hsite y
    have hx := (plaqCorners_subset_iff.1 ((plaqIn_fineSet_cast_iff hX).1 hp)).1
    rw [D₀.sp_toSeqDom, D₀.aC_toSeqDom, gradU, gradU, Dfw_cast, Dfw_cast]
    have hz : Dfw (C.spacing 0 : ℂ) P.U μ ((0 : Form1 N C.size) ν) x = 0 := by
      simp [Dfw, Ad]
    rw [hz, sub_zero]
    exact (sq_mul_norm_gradU_le_unitNorm (C.spacing_pos i).le (μ, ν)).trans (hunit hx hy)
  · intro μ ν y _ hP
    obtain ⟨x, rfl⟩ := hsite y
    rw [SecondEntryForms.cast_K_apply_cast]
    exact hF.isFormOf.K_mem x μ ν ((plaqIn_fineSet_cast_iff hX).1 hP)
  · intro μ ν y _ hP
    obtain ⟨x, rfl⟩ := hsite y
    rw [SecondEntryForms.cast_K_apply_cast, SecondEntryForms.cast_K_apply_cast]
    exact hF.isFormOf.K_antisymm x μ ν ((plaqIn_fineSet_cast_iff hX).1 hP)
  · intro i y hy μ ν _ hP
    obtain ⟨x, rfl⟩ := hsite y
    have hpx := (plaqIn_fineSet_cast_iff hX).1 hP
    rw [SecondEntryForms.cast_K_apply_cast, D₀.sp_toSeqDom]
    exact (hsize (plaqCorners_subset_iff.1 hpx).1 hy).K_le x (Finset.mem_singleton_self x) μ ν hpx
  · intro i y hy μ ν y' γ _ hB hyy hd hγ
    obtain ⟨x, rfl⟩ := hsite y
    obtain ⟨x', rfl⟩ := hsite y'
    have h0 (q : Fin 4 × Fin 4) : (0 : Fin 4 → ℤ) ∈ squareOffsets q.1 q.2 := by simp [squareOffsets]
    have hK := (hsize (D₀.mem_of_pairBox_subset_toTorus (h0 (μ, ν)) hB) hy).K_holder
    rw [plaqCell_eq_squareOffsets] at hK
    rw [D₀.sp_toSeqDom, ← le_div_iff₀' (pow_pos (C.spacing_pos i) 2)]
    exact D₀.holderTerm_le_of_holderBoundOn h0 (g := fun q ↦ (F.cast D₀.size_eq_N0).K q.1 q.2) (fun q x ↦ SecondEntryForms.cast_K_apply_cast D₀.size_eq_N0 F _ _ x) hK (μ, ν) hB (Finset.mem_singleton_self x) hyy hd hγ
  · intro μ y hI
    obtain ⟨x, rfl⟩ := hsite y
    rw [SecondEntryForms.cast_p_apply_cast]
    exact hF.isFormOf.p_mem _ ((isInteriorBond_fineSet_cast_iff hX).1 hI)
  · intro i y hy μ hI
    obtain ⟨x, rfl⟩ := hsite y
    have hb := (isInteriorBond_fineSet_cast_iff hX).1 hI
    rw [SecondEntryForms.cast_p_apply_cast, D₀.sp_toSeqDom]
    exact (hsize (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1 hy).p_le (μ, x) hb (Finset.mem_singleton_self x)
  · -- the second entry
    intro μ y hI
    obtain ⟨x, rfl⟩ := hsite y
    have hb := (isInteriorBond_fineSet_cast_iff hX).1 hI
    have h₁ := hF.isFormOf.eq _ hb
    have h₂ : D0 (C.spacing 0 : ℂ) P.U F.ψ μ x = 0 := by rw [hF.ψ_eq]; simp [D0, Dfw, Ad]
    rw [h₂, add_zero, sub_eq_iff_eq_add'] at h₁
    rw [Form1.cast_apply_cast, Form1.cast_apply_cast, ZoneSetup.entry, ZoneSetup.entry, h₁, D₀.aC_toSeqDom, SecondEntryForms.Ds2_cast_apply_cast, SecondEntryForms.cast_p_apply_cast, add_assoc]

end CoreLean.WilsonLoop

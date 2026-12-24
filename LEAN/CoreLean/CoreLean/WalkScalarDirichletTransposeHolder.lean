module

public import CoreLean.WalkScalarDirichletTransposeWalk
public import CoreLean.WalkScalarDirichletHolderAll

@[expose] public section

/-! Source-only Holder estimates for the transposed scalar walk. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

/-- The reversed-walk coefficient after summing the nearby source blocks. -/
noncomputable def scalarTransposeHolderWalkCoeff (S : SeqDom) (N : ℕ)
    (α β C₁ C₂ b Z I : ℝ) : ℝ :=
  let δ := dsf0 S
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let ρ := (7 / 8 * δ - ε) / 2
  let J := Real.sqrt N * Cuw1 S S N δ α C₁ 0 * S.L
  let C₀ := scalarTransposeTerminalHolderCoeff S N δ α β C₁ Z I
  let Cpos := max 0 ((1 + 12 * S.L * α) *
    ((Z + I * Km1 S C₁ + I) * Qc S N δ β * PE S S N δ C₁ C₂)) / b * J
  let E := Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2))
  let Cz := (1 + 12 * S.L * α) * (2 * I) * J * S.L * E
  let n := 16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ 4
  n * max 0 (max C₀ (max Cpos Cz)) * E
-- The support and zero-exponent cases use the pointwise profile of the reversed term.
/-- The local Holder bound of the transposed walk with a signed difference
on its source, including all lengths and the enlarged source block. -/
theorem scalar_dirichlet_transpose_walk_holder_all (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ b : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (hb : 0 < b) (hbE : bSE S S N (dsf0 S) C₁ C₂ ≤ b)
    (hsum : (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (q : Cube) (l : List Cube) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hLast : (toDomainsDirichlet S hM hR hD).InD (WalksG.lastCube q l))
    (y : Bp S) (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ x, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf x y.1 : ℝ) → ζ x = 0)
    (hζI : ∀ x, |ζ x| ≤ I)
    (hζZ : ∀ x w, (Blocks.d1 x w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 →
      |ζ x - ζ w| ≤ Z * ((Blocks.d1 x w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β) :
    let C := scalarTransposeHolderWalkCoeff S N α β C₁ C₂ b Z I
    0 ≤ C ∧ ∀ (s : Bool) (κ : Fin 4) (z : Bp S) (f : Form) {A : ℝ}, 0 ≤ A →
      (∀ x, (S.L : ℝ) ^ S.toDomSeq.sc z.1 ≤ (Blocks.dinf x z.1 : ℝ) → f x = 0) →
      (∀ x, ‖f x‖ ≤ A) →
      ∀ Dω : ℝ, WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (q :: l).reverse.tail y z Dω →
        let δ := dsf0 S
        let c := (S.toContSeq).c1 (3 / 8) δ
        let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
        Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
          (fun (_ : Unit) x => (ζ x : ℂ) • scalarDirichletWalkT hM hR hme heM hD U q l (Dd s U κ f) x) ≤
          C * (S.L : ℝ) ^ S.toDomSeq.sc y.1 * (b * c) ^ l.length * Real.exp (-((7 / 8 * δ - ε) / 2 * Dω)) * A := by
  classical
  obtain ⟨F₀, hbond₀⟩ := hframe q hq
  obtain ⟨F, hbond⟩ := hframe (WalksG.lastCube q l) hLast
  let δ := dsf0 S
  let c := (S.toContSeq).c1 (3 / 8) δ
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let ρ := (7 / 8 * δ - ε) / 2
  let a := (S.L : ℝ) ^ S.toDomSeq.sc y.1
  let J := Real.sqrt N * Cuw1 S S N δ α C₁ 0 * S.L
  let C₀ := scalarTransposeTerminalHolderCoeff S N δ α β C₁ Z I
  let Cpos := max 0 ((1 + 12 * S.L * α) * ((Z + I * Km1 S C₁ + I) * Qc S N δ β * PE S S N δ C₁ C₂)) / b * J
  let E := Real.exp (ρ * (8 * (S.L : ℝ) ^ 2 + 2))
  let Cz := (1 + 12 * S.L * α) * (2 * I) * J * S.L * E
  let C := max 0 (max C₀ (max Cpos Cz))
  let n := 16 * ((S.L : ℝ) + 3) ^ 4 * (S.L : ℝ) ^ 4
  have hα := F.estimate.hα0
  have hδ : 0 < δ := dsf0_pos S
  have hε₀ : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hε₁ : ε ≤ δ / 8 := logL_div_le S hδ ((r1_716_le S hδ).trans hsum)
  have hρ : 0 ≤ ρ := by dsimp only [ρ]; linarith only [hδ, hε₁]
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hC : 0 ≤ C := le_max_left _ _
  have hJ : 0 ≤ J := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (scalar_walk_first_sup_coeff_nonneg S N 0 hδ.le hα hC₁)) (Nat.cast_nonneg S.L)
  change 0 ≤ n * C * E ∧ _
  refine ⟨by positivity, ?_⟩
  intro s κ z f A hA hf hfA Dω hDω δ' c' ε'
  let W := scalarDirichletWalkTLinear hM hR hme heM hD U q l * DdL s U κ
  let K := C * a * (b * c) ^ l.length
  have hK : 0 ≤ K := by dsimp only [K, a]; positivity
  have hBlock (p : Bp S) (D' : ℝ)
      (hD' : WalksG.IsLow (ptsB hM hR) (fun (x w : Bp S) => S.dF x.1 w.1) (q :: l).reverse.tail y p D')
      (f₀ : Form) (A₀ : ℝ) (hA₀ : 0 ≤ A₀)
      (hf₀ : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 → f₀ x = 0)
      (hAf₀ : ∀ x, ‖f₀ x‖ ≤ A₀) :
      Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • W f₀ x) ≤
        K * Real.exp (-(ρ * D')) * A₀ := by
    let v := scalarDirichletWalkT hM hR hme heM hD U q l (Dd s U κ f₀)
    have hWv : W f₀ = v := scalar_dirichlet_walkT_linear_apply hM hR hme heM hD U q l (Dd s U κ f₀)
    rw [hWv]
    have hzero (h : ∀ x, (ζ x : ℂ) • v x = 0) :
        Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • v x) = 0 := by
      refine le_antisymm ((Transports.holderNorm_le_iff le_rfl).2 ?_) Transports.holderNorm_nonneg
      intro i x x' path hne hd hp
      rw [h x, h x']
      simp [Ad]
    by_cases hz : p ∈ ptsB hM hR q
    swap
    · have hcut := cutoff_Dd_zero hM hR hD U s κ q p hz hf₀
      have hv : v = 0 := by
        rw [← hWv]
        change scalarDirichletWalkTLinear hM hR hme heM hD U q l (Dd s U κ f₀) = 0
        unfold scalarDirichletWalkTLinear
        simp only [LinearMap.smul_apply, mul_apply_eq_comp, hcut, map_zero, smul_zero]
      rw [hzero (by simp [hv])]
      positivity
    by_cases hy : y.1 ∈ ptsQt hM hR (q := WalksG.lastCube q l) ∧ S.ef y.1 ∈ ΩD
    swap
    · refine (hzero fun x => ?_).trans_le (by positivity)
      by_cases hζ : ζ x = 0
      · rw [hζ, Complex.ofReal_zero, zero_smul]
      have hx : (Blocks.dinf x y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 :=
        lt_of_not_ge fun h => hζ (hζs x h)
      have hcut : hWDir S hM hR hD (WalksG.lastCube q l) x = 0 ∨ S.ef x ∉ ΩD := by
        by_cases hyD : S.ef y.1 ∈ ΩD
        · apply Or.inl
          by_contra hne
          exact hy ⟨Finset.mem_filter.2 ⟨y.2, x, hx, x, by rw [dinf_self'' S]; omega,
            dir_cutoff_ne_zero hM hR hD hne⟩, hyD⟩
        · have hj := scale_zero_of_outside_wide (T := S) (S.ef ⁻¹' ΩD) hWide y.1 hyD
          rw [hj, pow_zero] at hx
          have hxN : Blocks.dinf x y.1 < 1 := by exact_mod_cast hx
          have h0 : Blocks.dinf x y.1 = 0 := by omega
          have he := eq_of_dinf_zero S h0
          exact Or.inr (he.symm ▸ hyD)
      rw [show v x = 0 from scalar_dirichlet_transpose_zero_of_output hM hR hme heM hD U q l (Dd s U κ f₀) x hcut,
        smul_zero]
    by_cases hβ : β = 0
    · subst β
      let R := J * (b * c) ^ l.length * A₀
      have hR₀ : 0 ≤ R := by dsimp only [R]; positivity
      have hProf (w : Bp S) (Dw : ℝ) (hDw : WalksG.IsLow (ptsB hM hR) (fun (x r : Bp S) => S.dF x.1 r.1)
          (q :: l).reverse.tail w p Dw) :
          nrmB S v w ≤ R * ((S.L : ℝ) ^ S.toDomSeq.sc w.1) ^ (1 : ℕ) * Real.exp (-(ρ * Dw)) := by
        have h := scalar_dirichlet_transpose_walk_source_sup hM hR hme heM hD U hM₃ hα hC₁ hLip hC₂ hSecond
          hframe hb hbE hsum s κ q l w p f₀ hf₀ hA₀ hAf₀ Dw hDw
        refine h.trans_eq ?_
        simp only [pow_one]
        dsimp only [R, J, ρ, δ, ε, c]
        ring
      have h := scalar_dirichlet_walk_holder_zero_of_profile hM hR hme heM hD hM₃ hLast U F (hW _ hLast)
        hbond hRM (q :: l).reverse.tail y p hy.1 hy.2 hSize v ζ hI hR₀ hρ 1
        (fun x hx => hζs x (by exact_mod_cast hx)) hζI hD' hProf
      refine h.trans ?_
      have hCz : Cz ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hprod : 0 ≤ a * (b * c) ^ l.length * Real.exp (-(ρ * D')) * A₀ := by dsimp only [a]; positivity
      refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_right hCz hprod).trans_eq (by dsimp only [K]; ring))
      simp only [pow_one]
      dsimp only [Cz, R, E, a]
      ring
    · have hpos : 0 < β := lt_of_le_of_ne hβ₀ (Ne.symm hβ)
      induction l using List.reverseRecOn with
      | nil =>
        have h := scalar_dirichlet_transpose_terminal_holder hM hR hme heM hD U hM₃ hq hC₁ hLip
          F₀ (hW q hq) hbond₀ s κ hy.1 ((mem_ptsB hM hR).1 hz) hy.2 hSize hpos hβ₁ hA₀
          f₀ hf₀ hAf₀ ζ hZ hI hζs hζI hζZ
        dsimp only [v]
        rw [scalar_dirichlet_walk_transpose_apply_with_compression hM hR hme heM hD U]
        simp only [List.reverse_nil, WalksG.applyE, List.length_nil, pow_zero, one_smul]
        refine h.trans ?_
        have hD₀ : D' ≤ S.dF y.1 p.1 := hD'
        have hρδ : ρ ≤ δ := by dsimp only [ρ]; linarith only [hδ, hε₀]
        have hdec : Real.exp (-(δ * S.dF y.1 p.1)) ≤ Real.exp (-(ρ * D')) :=
          Real.exp_le_exp.2 (neg_le_neg ((mul_le_mul_of_nonneg_left hD₀ hρ).trans
            (mul_le_mul_of_nonneg_right hρδ (S.dF_nonneg _ _))))
        have hC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
        dsimp only [K]
        simp only [List.length_nil, pow_zero, mul_one]
        have ha₀ : 0 ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 := pow_nonneg (Nat.cast_nonneg S.L) _
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hC₀ ha₀)
          hdec (Real.exp_pos _).le (mul_nonneg hC ha₀)) hA₀
      | append_singleton l qn _ =>
        have hqr : WalksG.lastCube q (l ++ [qn]) = qn := WalksG.lastCube_append qn q l
        have hqn : (toDomainsDirichlet S hM hR hD).InD qn := hqr ▸ hLast
        have hyqn : y.1 ∈ ptsQt hM hR (q := qn) := hqr ▸ hy.1
        have hDqn : WalksG.IsLow (ptsB hM hR) (fun (x p : Bp S) => S.dF x.1 p.1) (l.reverse ++ [q]) y p D' := by
          simpa only [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.cons_append, List.tail_cons, List.append_assoc, List.reverse_nil, List.nil_append] using hD'
        have h := scalar_dirichlet_transpose_positive_holder hM hR hme heM hD U hM₃ hC₁ hLip hC₂ hSecond
          hframe hqn (hW qn hqn) hb hbE hsum s κ q l y p hyqn hy.2 hSize hpos hβ₁ ζ hZ hI hζs hζI hζZ
          f₀ hf₀ hA₀ hAf₀ D' hDqn
        refine h.trans ?_
        have hCp : Cpos ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have hprod : 0 ≤ a * (b * c) ^ (l.length + 1) * Real.exp (-(ρ * D')) * A₀ := by dsimp only [a]; positivity
        calc
          _ = Cpos * (a * (b * c) ^ (l.length + 1) * Real.exp (-(ρ * D')) * A₀) := by
            dsimp only [Cpos, J, a, ρ, δ, c, ε]
            ring
          _ ≤ C * (a * (b * c) ^ (l.length + 1) * Real.exp (-(ρ * D')) * A₀) :=
            mul_le_mul_of_nonneg_right hCp hprod
          _ = _ := by dsimp only [K]; simp only [List.length_append, List.length_singleton]; ring
  have h := scalar_holder_of_enlarged_source hM hR U hRM β ζ W (ptsB hM hR) (q :: l).reverse.tail
    y z hρ hK hDω hBlock f hA hf hfA
  have hWf : W f = scalarDirichletWalkT hM hR hme heM hD U q l (Dd s U κ f) :=
    scalar_dirichlet_walkT_linear_apply hM hR hme heM hD U q l (Dd s U κ f)
  rw [hWf] at h
  refine h.trans_eq ?_
  change n * (K * E * Real.exp (-(ρ * Dω)) * A) = n * C * E * a * (b * c) ^ l.length * Real.exp (-(ρ * Dω)) * A
  dsimp only [K]
  ring

end CoreLean.WalkLocal

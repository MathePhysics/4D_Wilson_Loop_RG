module

public import CoreLean.WalkScalarDirichletFirstHolder
public import CoreLean.WalkScalarDirichletMixedSupWalk

@[expose] public section

/-! Mixed Hölder estimates for concrete scalar walks of every length. -/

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

/-- The mixed Hölder coefficient from the empty walk and the positive-length chain. -/
noncomputable def scalarMixedHolderCoeff (T S : SeqDom) (N : ℕ)
    (α β γ C₁ C₂ B_w Z I : ℝ) : ℝ :=
  let δ := dsf0 S
  let B_e := max 0 (Real.sqrt N * KEu S S N δ α (min γ (1 / 2)) C₁ C₂) * (S.L : ℝ) ^ S.mM
  let P := scalarFirstHolderCoeff T S N δ α β C₁ C₂ Z I
  let E := (1 + 12 * S.L * α) * KHu T N δ α β (Km1 S C₁) (Km2 S C₁ C₂) * (Z + I)
  max (max 0 E) (P * S.L * (B_e / B_w))
-- The same mixed chain controls all positive lengths. The empty walk is the local inverse factor.
/-- The mixed scalar walk estimate in the transported output Hölder norm on a
retained block, for positive output exponents below one. -/
theorem scalar_dirichlet_walk_mixed_holder (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α C₁ C₂ B_w : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|) (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hW : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      WideDom (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hB_w : 0 < B_w) (hcoef : Cw S N (dsf0 S) α C₁ C₂ ≤ B_w)
    (hsum : (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q) (y : Bp S) (hy : y.1 ∈ ptsQt hM hR (q := q))
    (hyD : S.ef y.1 ∈ ΩD) (hSize : 2 * S.L ^ S.toDomSeq.sc y.1 < SequenceAverages.N0 S)
    {β γ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hγ : β ≤ γ)
    (ζ : Fine → ℝ) {Z I : ℝ} (hZ : 0 ≤ Z) (hI : 0 ≤ I)
    (hζs : ∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y.1 ≤ (Blocks.dinf z y.1 : ℝ) → ζ z = 0)
    (hζI : ∀ z, |ζ z| ≤ I)
    (hζZ : ∀ z w, (Blocks.d1 z w : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 →
      |ζ z - ζ w| ≤ Z * ((Blocks.d1 z w : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarMixedHolderCoeff T S N α β γ C₁ C₂ B_w Z I
    0 ≤ C ∧ ∀ (s : Bool) (κ : Fin 4) (t : Bool) (ν : Fin 4)
      (l : List Cube) (y' : Bp S) (f : Form) {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ z, (S.L : ℝ) ^ S.toDomSeq.sc y'.1 ≤ (Blocks.dinf z y'.1 : ℝ) → f z = 0) →
      (∀ z, ‖f z‖ ≤ A) →
      Transports.holderNorm S.L (S.toDomSeq.sc y'.1) U γ (fun (_ : Unit) => f) ≤ B →
      ∀ Dω : ℝ, WalksG.IsLow (ptsB hM hR) (fun (x z : Bp S) => S.dF x.1 z.1) l y y' Dω →
        let H := hCDir (N := N) S hM hR hD
        let G := fun q => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
          (scalarCubeOp hM hR hme heM hD U q)
        let Δ := DeltaS S.toDomSeq U (Wf S U)
        let b := B_w / (S.L : ℝ) ^ S.mM
        let c := (S.toContSeq).c1 (3 / 8) (dsf0 S)
        let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
        Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
          (fun (_ : Unit) z => (ζ z : ℂ) • Dd s U κ (WalksG.walkTerm Δ H G q l (Dd t U ν f)) z) ≤
          C * (b * c) ^ l.length * Real.exp (-((7 / 8 * dsf0 S - ε) / 2 * Dω)) * (B + 3 * A) := by
  classical
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let δ := dsf0 S
  let βp := min γ (1 / 2)
  let M := (S.L : ℝ) ^ S.mM
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let Cfirst := scalarFirstHolderCoeff T S N δ α β C₁ C₂ Z I
  let Cempty := (1 + 12 * S.L * α) * KHu T N δ α β (Km1 S C₁) (Km2 S C₁ C₂) * (Z + I)
  let B_e := max 0 (Real.sqrt N * KEu S S N δ α βp C₁ C₂) * M
  let Cpos := Cfirst * S.L * (B_e / B_w)
  let C := max (max 0 Cempty) Cpos
  have hδ : 0 < δ := dsf0_pos S
  have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hLp _
  have hβp₀ : 0 < βp := lt_min (hβ₀.trans_le hγ) (by norm_num)
  have hβp₁ : βp ≤ 1 / 2 := min_le_right _ _
  have hC : 0 ≤ C := (le_max_left 0 _).trans (le_max_left _ _)
  have hB_e : 0 ≤ B_e := mul_nonneg (le_max_left _ _) hM₀.le
  have hEnd : Real.sqrt N * KEu S S N δ α βp C₁ C₂ ≤ B_e / M := by
    dsimp only [B_e]
    rw [mul_div_cancel_right₀ _ hM₀.ne']
    exact le_max_right _ _
  have hε₀ : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hε₁ : ε ≤ δ / 8 := logL_div_le S hδ ((r1_716_le S hδ).trans hsum)
  have hρ : 0 ≤ (7 / 8 * δ - ε) / 2 := by linarith only [hδ, hε₁]
  obtain ⟨F, hbond⟩ := hframe q hq
  change 0 ≤ C ∧ _
  refine ⟨hC, ?_⟩
  intro s κ t ν l y' f A B hA hB hf hfA hfB Dω hDω
  let Φ (g : Form) := Transports.holderNorm S.L (S.toDomSeq.sc y.1) U β
    (fun (_ : Unit) z => (ζ z : ℂ) • Dd s U κ g z)
  have hs := holderNorm_le_at_smaller_exponent U S.Lpos (S.toDomSeq.sc y'.1) hγ f |>.trans hfB
  have hsp := holderNorm_le_at_smaller_exponent U S.Lpos (S.toDomSeq.sc y'.1)
    (show βp ≤ γ from min_le_left _ _) f |>.trans hfB
  induction l using List.reverseRecOn with
  | nil =>
    dsimp only
    simp only [WalksG.walkTerm, List.map_nil, List.prod_nil, List.length_nil, mul_one, pow_zero]
    by_cases hy' : y'.1 ∈ ptsQt hM hR (q := q)
    · have hb := scalar_dirichlet_walk_single_mixed_holder hM hR hme heM hD U hM₃ hq hC₁ hLip hC₂ hSecond
        F (hW q hq) hbond s κ t ν hy hy' hyD hSize hβ₀ hβ₁ hA hB f hf hfA hs
        ζ hZ hI hζs hζI hζZ
      have hdec : Real.exp (-(7 / 8 * δ * S.dF y.1 y'.1)) ≤ Real.exp (-((7 / 8 * δ - ε) / 2 * Dω)) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        exact (mul_le_mul_of_nonneg_left hDω hρ).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hδ, hε₀]) (S.dF_nonneg _ _))
      refine hb.trans ?_
      change _ ≤ C * Real.exp (-((7 / 8 * δ - ε) / 2 * Dω)) * (B + 3 * A)
      have hBC : 0 ≤ B + 3 * A := by positivity
      calc
        _ = Cempty * Real.exp (-(7 / 8 * δ * S.dF y.1 y'.1)) * (B + 3 * A) := by dsimp only [Cempty]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul ((le_max_right 0 _).trans (le_max_left _ _))
          hdec (Real.exp_pos _).le hC) hBC
    · have hcut : hCDir (N := N) S hM hR hD q (Dd t U ν f) = 0 :=
        scalar_dirichlet_cutoff_source_Dd_zero hM hR hD U y'.2 hy' hf t ν
      simp only [mul_apply_eq_comp, hcut, map_zero]
      have hnon : 0 ≤ C * Real.exp (-((7 / 8 * δ - ε) / 2 * Dω)) * (B + 3 * A) := by positivity
      refine (Transports.holderNorm_le_iff hnon).2 ?_
      intro i x x' path hne hd hpath
      cases s <;> simpa [Dd, Dfw, Dbw, Ad] using hnon
  | append_singleton l qn _ =>
    have hK : 0 ≤ Cfirst := le_max_left _ _
    have hFirst := fun g => scalar_dirichlet_first_holder_blocks hM hR hme heM hD U hM₃ hq
      hC₁ hLip hC₂ hSecond F (hW q hq) hbond s κ y hy hyD hSize hβ₀ hβ₁ g ζ hZ hI hζs hζI hζZ
    have hb := scalar_dirichlet_walk_mixed_of_first_bound hM hR hme heM hD U hM₃
      hC₁ hLip hC₂ hSecond hframe hW hB_w hB_e hcoef hsum t ν q qn l y y' Φ hK hFirst
      hβp₀ hβp₁ hA hB hEnd f hf hfA hsp Dω hDω
    refine hb.trans ?_
    simp only [List.length_append, List.length_singleton]
    have hc : 0 ≤ (S.toContSeq).c1 (3 / 8) δ := by unfold Summation.ContSeq.c1; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg
        (mul_nonneg (div_nonneg hB_w.le hM₀.le) hc) _)) (Real.exp_pos _).le) (by positivity)

end CoreLean.WalkLocal

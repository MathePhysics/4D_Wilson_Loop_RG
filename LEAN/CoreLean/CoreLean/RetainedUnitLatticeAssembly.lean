import CoreLean.RetainedUnitLatticeFirst
import CoreLean.RetainedFluctuationPropagatorReal
import CoreLean.RetainedUnitVertexL2
import CoreLean.RetainedUnitCircInput
import CoreLean.RetainedUnitLatticePositivity

/-! # `thm:unit-lattice`(i): the assembly at the minimiser `A = H₁μ`

The minimiser is in the Landau gauge: `RD^*H₁μ = 0` by the gauge identities of `(F₁, H₁)` (a clause of the Landau
theorem), so `λ_{H₁μ} = 0` and `𝒫H₁μ = H₁μ` (`dirichletPcal_H1`). The bound of Poincaré is therefore applied at the
supported form `H₁μ` itself (F563). -/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators CompressedInverse MultiscaleAverages RetainedGauge

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- **The minimiser is in the Landau gauge**: at the current `J = J(V)`, `𝒫H₁μ = H₁μ`. -/
theorem dirichletPcal_H1 (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) (hC : WalkLocal.RetainedLandauCurrentClauses hG ΩD V J)
    (hJ : J = current (PairConcrete.aC S) hG V) (μ : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    WalkLocal.dirichletPcal hG ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ (WalkLocal.dirichletH1 hG ΩD V J μ) =
      WalkLocal.dirichletH1 hG ΩD V J μ := by
  have hI := (hC hJ).2.2.2.1
  have hcomp : SFBounds.RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
      (WalkLocal.retainedLandauDs hG ΩD V (WalkLocal.dirichletH1 hG ΩD V J μ)) = 0 :=
    congrArg (fun K : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) => K μ) hI.2.2.2
  have hH : piF1 hG (S.ef ⁻¹' ΩD) (WalkLocal.dirichletH1 hG ΩD V J μ) = WalkLocal.dirichletH1 hG ΩD V J μ :=
    P_cinv (piF1_idem hG (S.ef ⁻¹' ΩD)) _
  change SFBounds.RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (piF0 hG (S.ef ⁻¹' ΩD)
    ((Ds1L (PairConcrete.aC S) V) (piF1 hG (S.ef ⁻¹' ΩD) (WalkLocal.dirichletH1 hG ΩD V J μ)))) = 0 at hcomp
  rw [hH, WalkLocal.retainedFluctuation_RsD_piF0 hG ΩD V] at hcomp
  change WalkLocal.dirichletH1 hG ΩD V J μ - D0L (PairConcrete.aC S) V
    (Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (SFBounds.RsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD)
      (Ds1L (PairConcrete.aC S) V (WalkLocal.dirichletH1 hG ΩD V J μ)))) = _
  rw [hcomp, map_zero, map_zero, sub_zero]

/-- **The energy at the minimiser is at most the first term** (steps 2a, 2b at `A = H₁μ`, `𝒫A = A`):
`re⟨A, Δ(U)A⟩ − re⟨A, Δ^{(2)}A⟩ ≤ re(⟨μ, (QG₁Q^*)^{-1}μ⟩ − ⟨μ, 𝖺μ⟩)` at the current `J = J(U)`. -/
theorem energy_le_first (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (hInv : WalkLocal.RetainedPropagatorInvertible hG ΩD U)
    (hC : WalkLocal.RetainedLandauCurrentClauses hG ΩD U (current (PairConcrete.aC S) hG U))
    (hK : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD))
      (WalkLocal.dirichletG1Operator hG ΩD U (current (PairConcrete.aC S) hG U))))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG U
        (WalkLocal.dirichletG1 hG ΩD U (current (PairConcrete.aC S) hG U)) (ΩD := ΩD))))
    {μ : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ} (hμ : ∀ c, μ c ∈ G.lie)
    (hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds S ΩD → μ c = 0)
    (hQA : ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) logM U
        (WalkLocal.dirichletH1 hG ΩD U (current (PairConcrete.aC S) hG U) μ) c = μ c)
    (hQH : ∀ c, (Qseq S (fun _ => True) logM U
        (WalkLocal.dirichletH1 hG ΩD U (current (PairConcrete.aC S) hG U) μ) c)ᴴ =
      Qseq S (fun _ => True) logM U (WalkLocal.dirichletH1 hG ΩD U (current (PairConcrete.aC S) hG U) μ) c)
    (hRH : ∀ x, (SFBounds.RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)
      (SequenceOperators.Ds1L (PairConcrete.aC S) U
        (WalkLocal.dirichletH1 hG ΩD U (current (PairConcrete.aC S) hG U) μ)) x)ᴴ =
      SFBounds.RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD)
      (SequenceOperators.Ds1L (PairConcrete.aC S) U
        (WalkLocal.dirichletH1 hG ΩD U (current (PairConcrete.aC S) hG U) μ)) x) :
    (ConcretePairing.pairForm1 (PairConcrete.aC S)
        (WalkLocal.dirichletH1 hG ΩD U (current (PairConcrete.aC S) hG U) μ)
        (CoreLean.hessLin ((SequenceAverages.a0 S : ℝ) : ℂ) hG (PairConcrete.aC_ne S) U
          (WalkLocal.dirichletH1 hG ΩD U (current (PairConcrete.aC S) hG U) μ))).re -
      (ConcretePairing.pairForm1 (PairConcrete.aC S)
        (WalkLocal.dirichletH1 hG ΩD U (current (PairConcrete.aC S) hG U) μ)
        (WalkLocal.dirichletDelta2 hG ΩD U (current (PairConcrete.aC S) hG U)
          (WalkLocal.dirichletH1 hG ΩD U (current (PairConcrete.aC S) hG U) μ))).re ≤
      (SequenceIndex.pairLB S N μ (WalkLocal.retainedLayerInverseL hG ΩD U
          (WalkLocal.dirichletG1 hG ΩD U (current (PairConcrete.aC S) hG U)) μ) -
        SequenceIndex.pairLB S N μ (ConcretePairing.mulW
          (fun c : SequenceIndex.LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) μ)).re := by
  set J := current (PairConcrete.aC S) hG U
  set A := WalkLocal.dirichletH1 hG ΩD U J μ
  have h1 := first_bound_at hG S ΩD U J hInv hK hL hμ hsupp hQA hQH hRH
  have hPA : piF1 hG (S.ef ⁻¹' ΩD) A = A := P_cinv (piF1_idem hG (S.ef ⁻¹' ΩD)) _
  have h2 := landau_first_identity hG S ΩD U hInv hC A hPA
  have h3 := dirichletPcal_H1 hG S ΩD U J hC rfl μ
  simp only at h2
  rw [h3] at h2
  rw [h2] at h1
  simpa [Complex.sub_re] using h1

/-- **`⟨A, Δ(U)A⟩ = ‖D_UA‖² + ⟨A, Δ'(U)A⟩`** (`Δ = D^*D + Δ'`, `lem:covariance`(i)). -/
lemma pair_hessLin_split (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    ConcretePairing.pairForm1 (PairConcrete.aC S) A
        (CoreLean.hessLin (PairConcrete.aC S) hG (PairConcrete.aC_ne S) U A) =
      pair2 (PairConcrete.aC S) (D1 (PairConcrete.aC S) U A) (D1 (PairConcrete.aC S) U A) +
        ConcretePairing.pairForm1 (PairConcrete.aC S) A (hessPL hG S U A) := by
  have e : CoreLean.hessLin (PairConcrete.aC S) hG (PairConcrete.aC_ne S) U A = DDL S U A + hessPL hG S U A := by
    simp only [hessPL, LinearMap.sub_apply, add_sub_cancel]
  rw [e, map_add]
  congr 1
  rw [ConcretePairing.pairForm1_apply]
  refine (CoreLean.pair2_D1 (PairConcrete.aC S) U A (D1 (PairConcrete.aC S) U A) fun μ ν _ => ?_).symm
  funext x
  exact D1_swap _ U A μ ν x

/-- **The bound of Poincaré at the minimiser** (step 3 with `G₁`): for `A = H₁μ` real,
`‖a⁻¹A‖₂² ≤ C_G re⟨μ, (QG₁Q^*)^{-1}μ⟩`, the hypotheses on `G₁op` being those of `poincare_of_green`. -/
theorem poincare_at_minimiser (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S))
    (hK : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (WalkLocal.dirichletG1Operator hG ΩD U J)))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds S ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG U (WalkLocal.dirichletG1 hG ΩD U J) (ΩD := ΩD))))
    (hTop : ∀ A ∈ WalkLocal.retainedRealForms hG ΩD,
      piF1 hG (S.ef ⁻¹' ΩD) (WalkLocal.dirichletG1Operator hG ΩD U J A) ∈ WalkLocal.retainedRealForms hG ΩD)
    (hsym : ∀ A C, ConcretePairing.pairForm1 (PairConcrete.aC S) (WalkLocal.dirichletG1 hG ΩD U J A) C =
      ConcretePairing.pairForm1 (PairConcrete.aC S) A (WalkLocal.dirichletG1 hG ΩD U J C))
    (hpos : ∀ A ∈ WalkLocal.retainedRealForms hG ΩD,
      0 ≤ (ConcretePairing.pairForm1 (PairConcrete.aC S) (WalkLocal.dirichletG1 hG ΩD U J A) A).re)
    {CG : ℝ} (hCG : 0 ≤ CG)
    (hcell : ∀ u : Form1 N (SequenceAverages.N0 S),
      ‖∑ x, ∑ i, ntr (u i x * WalkLocal.dirichletG1 hG ΩD U J u i x)‖ ≤
        CG * ∑ x, WalkLocal.vectorBlockSpacing S x ^ 2 * ∑ i, hs2 (u i x))
    (μ : SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ)
    (hreal : ∀ i x, WalkLocal.dirichletH1 hG ΩD U J μ i x ∈ G.lie) :
    wnorm S (WalkLocal.dirichletH1 hG ΩD U J μ) ≤
      CG * (SequenceIndex.pairLB S N μ
        (WalkLocal.retainedLayerInverseL hG ΩD U (WalkLocal.dirichletG1 hG ΩD U J) μ)).re := by
  have hA : WalkLocal.dirichletH1 hG ΩD U J μ ∈ WalkLocal.retainedRealForms hG ΩD :=
    ⟨P_cinv (piF1_idem hG (S.ef ⁻¹' ΩD)) _, hreal⟩
  have h := poincare_of_green hG S ΩD (WalkLocal.dirichletG1Operator hG ΩD U J) hK hTop hsym hpos hCG hcell _ hA
  rw [unit_first_term hG S ΩD U J hK hL μ]
  exact h

omit [NeZero N] in
lemma levelPoint_inj' (S : SeqDom) (j : ℕ) : Function.Injective (levelPoint S j) := by
  apply Lattices.emb_injective S.Lpos
  simp only [nn, ← SequenceAverages.L_eq]

open Classical in
omit [NeZero N] in
/-- **The constraint norm of `embB B`**: `Σ_c a_c² hs2((embB B)(c)) = Σ_{b ∈ 𝖻(𝒪)} hs2 B(b)`. -/
lemma sum_embB_hs2 (S : SeqDom) {n : ℕ} (hn : n < S.k) (B : Form1 N (nn (hS S) S.mT S.k n)) :
    ∑ c : LBond (oldSeq S n), c.ac ^ 2 * hs2 (embB S n B c) =
      ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) := by
  set P : LBond (oldSeq S n) → Prop := fun c =>
    ∃ b ∈ bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 with hP
  have hterm (c : LBond (oldSeq S n)) : c.ac ^ 2 * hs2 (embB S n B c) =
      if h : P c then hs2 (B h.choose.1 h.choose.2) else 0 := by
    unfold embB
    by_cases h : P c
    · rw [dif_pos h, dif_pos h, RegularAverages.hs2_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg c.ac_pos.le, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_pos c.ac_pos 2).ne', one_mul]
    · rw [dif_neg h, dif_neg h]
      simp [SFBounds.hs2_entries]
  simp only [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have h0 : ∑ c ∈ Finset.univ.filter (fun c => ¬P c), (if h : P c then hs2 (B h.choose.1 h.choose.2) else 0) = 0 :=
    Finset.sum_eq_zero fun c hc => by rw [dif_neg (Finset.mem_filter.1 hc).2]
  rw [h0, add_zero]
  symm
  refine Finset.sum_bij (fun b hb => (⟨((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4),
      isLayerBond_bO hn (Finset.mem_filter.1 hb).2⟩ : LBond (oldSeq S n))) ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, (Finset.mem_filter.1 hb).2, rfl⟩
  · intro b₁ _ b₂ _ he
    have e := congrArg Subtype.val he
    obtain ⟨-, e2⟩ := Prod.mk.inj e
    obtain ⟨e3, e4⟩ := Prod.mk.inj e2
    exact Prod.ext e4 (levelPoint_inj' S n e3)
  · intro c hc
    obtain ⟨b, hb, he⟩ := (Finset.mem_filter.1 hc).2
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, Subtype.ext he⟩
  · intro b hb
    have hPc : P ⟨((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4),
        isLayerBond_bO hn (Finset.mem_filter.1 hb).2⟩ := ⟨b, (Finset.mem_filter.1 hb).2, rfl⟩
    rw [dif_pos hPc]
    have hs : ((n, levelPoint S n hPc.choose.2, hPc.choose.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
        (n, levelPoint S n b.2, b.1) := hPc.choose_spec.2
    obtain ⟨-, e2⟩ := Prod.mk.inj hs
    obtain ⟨e3, e4⟩ := Prod.mk.inj e2
    have hb' : hPc.choose = b := Prod.ext e4 (levelPoint_inj' S n e3)
    rw [hb']

omit [NeZero N] in
/-- **`B = a_nQ_nA` at a layer bond of the level `n`** where `QA = embB B`: `B(κ, z) = LⁿQ_n(U)(a₀A)(κ, z)`, `B` vanishing
off `𝖻(𝒪)`. -/
lemma B_eq_Bq (S : SeqDom) {n : ℕ} (hn : n < S.k) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hB0 : ∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) {κ : Fin 4} {z : Site (nn (hS S) S.mT S.k n)}
    (hc : IsLayerBond (oldSeq S n) (n, levelPoint S n z, κ))
    (hQA : Qseq (oldSeq S n) (fun _ => True) logM U A ⟨_, hc⟩ = embB S n B ⟨_, hc⟩) :
    B κ z = Bq (hS S) S.mT S.k U n (((SequenceAverages.a0 S : ℝ) : ℂ) • A) κ z := by
  have hQ : Qcomp (hS S) S.mT S.k (fun _ => True) logM U n A κ z = embB S n B ⟨_, hc⟩ := by
    have e := hQA
    change Qcomp (hS S) S.mT S.k (fun _ => True) logM U n A κ (crd S n (levelPoint S n z)) = _ at e
    rwa [RetainedInteriorStraddling.levelCoordinates S hn.le z] at e
  have hac : ((LBond.ac (⟨_, hc⟩ : LBond (oldSeq S n)) : ℝ) : ℂ) = (((2 * hS S + 1 : ℕ) : ℂ)) ^ n *
      ((SequenceAverages.a0 S : ℝ) : ℂ) := by
    show ((Lattices.sp S.L S.k n : ℝ) : ℂ) = _
    rw [show (((2 * hS S + 1 : ℕ) : ℂ)) = (S.L : ℂ) by exact_mod_cast (SequenceAverages.L_eq S).symm]
    simp [Lattices.sp, SequenceAverages.a0]
  have hval : Bq (hS S) S.mT S.k U n (((SequenceAverages.a0 S : ℝ) : ℂ) • A) κ z =
      ((LBond.ac (⟨_, hc⟩ : LBond (oldSeq S n)) : ℝ) : ℂ) • embB S n B ⟨_, hc⟩ := by
    simp only [Bq, Pi.smul_apply, map_smul]
    rw [hQ, smul_smul, hac]
  rw [hval]
  by_cases hb : (κ, z) ∈ bO S n
  · have hP : ∃ b ∈ bO S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
        (⟨_, hc⟩ : LBond (oldSeq S n)).1 := ⟨(κ, z), hb, rfl⟩
    have hs : ((n, levelPoint S n hP.choose.2, hP.choose.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
        (n, levelPoint S n z, κ) := hP.choose_spec.2
    obtain ⟨-, e2⟩ := Prod.mk.inj hs
    obtain ⟨e3, e4⟩ := Prod.mk.inj e2
    have hch : hP.choose = (κ, z) := Prod.ext e4 (levelPoint_inj' S n e3)
    unfold embB
    have hne : ((LBond.ac (⟨_, hc⟩ : LBond (oldSeq S n)) : ℝ) : ℂ) ≠ 0 :=
      by exact_mod_cast (LBond.ac_pos (⟨_, hc⟩ : LBond (oldSeq S n))).ne'
    rw [dif_pos hP, smul_smul, mul_inv_cancel₀ hne, one_smul, hch]
  · rw [hB0 κ z hb]
    unfold embB
    rw [dif_neg, smul_zero]
    rintro ⟨b, hb', he⟩
    have he' : ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = (n, levelPoint S n z, κ) := he
    obtain ⟨-, e2⟩ := Prod.mk.inj he'
    obtain ⟨e3, e4⟩ := Prod.mk.inj e2
    have hbz : b = (κ, z) := Prod.ext e4 (levelPoint_inj' S n e3)
    subst hbz
    exact hb hb'

omit [NeZero N] in
/-- **The bonds of the plaquettes of `PsetC` are retained layer bonds of the old sequence** (`retPlaq_Pends`, the case
`μ > ν` by the symmetry of the four bonds). -/
lemma retBond_PsetC (S : SeqDom) {n : ℕ} (hn : n < S.k) (hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * Lattices.sp S.L S.k (n + 1)) → z ∈ ΩD)
    (p : Pl (hS S) S.mT S.k n) (hp : p ∈ PsetC S n) (κ : Fin 4) (z : Site (nn (hS S) S.mT S.k n))
    (hb : PlaqBond p.1 p.2.1 p.2.2 κ z) : RetBond S n ΩD κ z := by
  simp only [PsetC, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨μ, ν, y⟩ := p
  obtain ⟨hμν, hw⟩ := hp
  simp only at hμν hw hb
  rcases lt_or_gt_of_ne hμν with hlt | hgt
  · obtain ⟨-, h1, h2, h3, h4⟩ := retPlaq_Pends S hn hRM4 ΩD hΩD (μ, ν, y)
      (by simp only [Pends, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlt, hw⟩)
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h1, h2, h3, h4]
  · obtain ⟨-, h1, h2, h3, h4⟩ := retPlaq_Pends S hn hRM4 ΩD hΩD (ν, μ, y)
      (by simp only [Pends, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hgt, hw⟩)
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h4, h3, h2, h1]

open Classical in
/-- **`thm:unit-lattice`(i) from the steps** (A6, the assembly at `A = H₁μ`, `μ = embB B`). Steps 2 and 3 are derived
here from their inputs (`energy_le_first`, `pair_hessLin_split`, `poincare_at_minimiser`, `sum_embB_hs2`). The outputs
of steps 4–6 enter as inequalities on the actual objects: `eq:unit-circulations` (`Pcirc_wnorm`), `eq:unit-pairs`
(`pairs_sum`), the current (`unit_current_le`), and the bounds of `Δ'` and `Δ^{(2)}` in `ℓ²` (`hessP_l2_le`,
`vertex_l2_le`). The conclusion `re⟨B, Δ^{(n)}B⟩ ≥ (γ'/32)Σ_{𝖻(𝒪)} hs2 B` is `unit_positivity_conclusion_G1`. -/
theorem unit_lattice_i_core (S : SeqDom) {n : ℕ} (hn : n < S.k)
    (ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))
    (hΩD : ∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * Lattices.sp S.L S.k (n + 1)) → z ∈ ΩD)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hBlie : ∀ ρ z, B ρ z ∈ G.lie)
    -- the Landau theorem for the old sequence at `J = J(U)`
    (hInv : WalkLocal.RetainedPropagatorInvertible (S := oldSeq S n) hG ΩD U)
    (hC : WalkLocal.RetainedLandauCurrentClauses (S := oldSeq S n) hG ΩD U
      (current (PairConcrete.aC (oldSeq S n)) hG U))
    (hK : IsUnit (ckern (piF1 hG ((oldSeq S n).ef ⁻¹' ΩD))
      (WalkLocal.dirichletG1Operator (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U))))
    (hL : IsUnit (kerLin (ι := BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel (S := oldSeq S n) hG U
        (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U)) (ΩD := ΩD))))
    -- the minimiser `A = H₁μ`: its averages and reality
    (hQA : ∀ c ∈ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD,
      Qseq (oldSeq S n) (fun _ => True) logM U
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)) c = embB S n B c)
    (hQH : ∀ c, (Qseq (oldSeq S n) (fun _ => True) logM U
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)) c)ᴴ =
      Qseq (oldSeq S n) (fun _ => True) logM U
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)) c)
    (hRH : ∀ x, (SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1 ((oldSeq S n).ef ⁻¹' ΩD)
      (SequenceOperators.Ds1L (PairConcrete.aC (oldSeq S n)) U
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B))) x)ᴴ =
      SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1 ((oldSeq S n).ef ⁻¹' ΩD)
      (SequenceOperators.Ds1L (PairConcrete.aC (oldSeq S n)) U
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B))) x)
    (hreal : ∀ i x, WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B) i x ∈ G.lie)
    -- the bound of Poincaré for `G₁`
    (hTop : ∀ A ∈ WalkLocal.retainedRealForms (S := oldSeq S n) hG ΩD, piF1 hG ((oldSeq S n).ef ⁻¹' ΩD)
      (WalkLocal.dirichletG1Operator (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) A) ∈
        WalkLocal.retainedRealForms (S := oldSeq S n) hG ΩD)
    (hsym : ∀ A C, ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
      (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) A) C =
      ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n)) A
        (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) C))
    (hpos : ∀ A ∈ WalkLocal.retainedRealForms (S := oldSeq S n) hG ΩD,
      0 ≤ (ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
      (WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) A) A).re)
    {CG : ℝ} (hCG : 0 ≤ CG)
    (hcell : ∀ u : Form1 N (SequenceAverages.N0 (oldSeq S n)),
      ‖∑ x, ∑ i, ntr (u i x * WalkLocal.dirichletG1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) u i x)‖ ≤
        CG * ∑ x, WalkLocal.vectorBlockSpacing (oldSeq S n) x ^ 2 * ∑ i, hs2 (u i x))
    -- the outputs of steps 3 (the small terms), 4, 5, and 6
    {ε K₁ K₃ K₄ K₆ γ' : ℝ} (hε : 0 ≤ ε) (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hK₆ : 0 ≤ K₆)
    (hΔ : |(ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B))
        (hessPL hG (oldSeq S n) U
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)))).re| +
      |(ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B))
        (WalkLocal.dirichletDelta2 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U)
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)))).re| ≤
      K₃ * ε * wnorm (oldSeq S n)
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)))
    (hcirc : Pcirc S n (Vq (hS S) S.mT S.k U n) B / 2 ≤
      (81 / 64) * (pair2 (PairConcrete.aC (oldSeq S n))
        (D1 (PairConcrete.aC (oldSeq S n)) U
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)))
        (D1 (PairConcrete.aC (oldSeq S n)) U
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)))).re +
        K₁ * ε ^ 2 * wnorm (oldSeq S n)
          (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) (embB S n B)))
    (hGs : 0 ≤ (G2 S n σ.Vref B).re)
    (hpairs : (γ' - K₄ * ε) * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
      8 * (Pcirc S n (Vq (hS S) S.mT S.k U n) B / 2 + (G2 S n σ.Vref B).re))
    (hcur : |(-(2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
        (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U)
          (embB S n (σ.hmap fun c => σ.Ct2 B c))) (current (PairConcrete.aC (oldSeq S n)) hG U))).re| ≤
      K₆ * ε * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2))
    (hs0 : CG * ((81 / 64) * K₃ * ε + K₁ * ε ^ 2) ≤ 1 / 2)
    (hs : K₄ * ε / 16 + CG * ((81 / 64) * K₃ * ε + K₁ * ε ^ 2) / 2 + K₆ * ε ≤ γ' / 32) :
    γ' / 32 * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
      (unitForm hG S n ΩD U (current (PairConcrete.aC (oldSeq S n)) hG U) σ B).re := by
  set J := current (PairConcrete.aC (oldSeq S n)) hG U
  set μ := embB S n B
  set A := WalkLocal.dirichletH1 (S := (oldSeq S n)) hG ΩD U J μ
  have hμ : ∀ c, μ c ∈ G.lie := embB_mem_lie S n hBlie
  have hsupp : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD → μ c = 0 :=
    fun c hc => embB_supp S hn ΩD hΩD B c hc
  -- step 2: the energy and the first term
  have h2 := energy_le_first hG (oldSeq S n) ΩD U hInv hC hK hL hμ hsupp hQA hQH hRH
  have hsplit := pair_hessLin_split hG (oldSeq S n) U A
  -- step 3: the bound of Poincaré
  have h3 := poincare_at_minimiser hG (oldSeq S n) ΩD U J hK hL hTop hsym hpos hCG hcell μ hreal
  -- the constraint term
  have hb0 : (SequenceIndex.pairLB (oldSeq S n) N μ (ConcretePairing.mulW
      (fun c : SequenceIndex.LBond (oldSeq S n) => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) μ)).re =
      ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) := by
    rw [SequenceIndex.pairLB_symm, pairLB_mulW_re (oldSeq S n) _ _ (fun c => (hμ c).1) rfl]
    exact sum_embB_hs2 S hn B
  -- the form
  set T₁ := (SequenceIndex.pairLB (oldSeq S n) N μ (WalkLocal.retainedLayerInverseL (S := (oldSeq S n)) hG ΩD U
      (WalkLocal.dirichletG1 (S := (oldSeq S n)) hG ΩD U J) μ) - SequenceIndex.pairLB (oldSeq S n) N μ (ConcretePairing.mulW
        (fun c : SequenceIndex.LBond (oldSeq S n) => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) μ)).re with hT₁
  have hform : (unitForm hG S n ΩD U J σ B).re = T₁ +
      (-(2 * ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
        (WalkLocal.dirichletH1 (S := (oldSeq S n)) hG ΩD U J (embB S n (σ.hmap fun c => σ.Ct2 B c))) J)).re +
        (G2 S n σ.Vref B).re := by
    simp only [unitForm, firstOp, hT₁, LinearMap.sub_apply, map_sub, one_mul, Complex.add_re, Complex.sub_re,
      Complex.neg_re]
    ring
  rw [hform]
  set b := ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2)
  set X := (pair2 (PairConcrete.aC (oldSeq S n)) (D1 (PairConcrete.aC (oldSeq S n)) U A) (D1 (PairConcrete.aC (oldSeq S n)) U A)).re
  set a := wnorm (oldSeq S n) A
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => hs2_nonneg _
  -- `X − K₃εa ≤ T₁`
  have hlow : X - K₃ * ε * a ≤ T₁ := by
    have e := congrArg Complex.re hsplit
    simp only [Complex.add_re] at e
    have h1 := le_abs_self (ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n)) A (hessPL hG (oldSeq S n) U A)).re
    have h2' := neg_abs_le (ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n)) A
      (WalkLocal.dirichletDelta2 (S := (oldSeq S n)) hG ΩD U J A)).re
    have h2'' := neg_le_abs (ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n)) A (hessPL hG (oldSeq S n) U A)).re
    have h2a := le_abs_self (ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n)) A
      (WalkLocal.dirichletDelta2 (S := (oldSeq S n)) hG ΩD U J A)).re
    linarith
  -- `a ≤ C_G(T₁ + b)`
  have hpoinc : a ≤ CG * (T₁ + b) := by
    have e : T₁ + b = (SequenceIndex.pairLB (oldSeq S n) N μ (WalkLocal.retainedLayerInverseL (S := (oldSeq S n)) hG ΩD U
        (WalkLocal.dirichletG1 (S := (oldSeq S n)) hG ΩD U J) μ)).re := by
      rw [hT₁, ← hb0, Complex.sub_re]; ring
    rw [e]; exact h3
  exact UnitLatticeArith.unit_positivity_conclusion_G1 hb hGs hε hCG hK₁ hK₃ hK₄ hK₆ hcirc hpoinc hlow hpairs hcur
    hs0 hs

/-- **`eq:unit-circulations` at the minimiser** (the `hcirc` of `unit_lattice_i_core`): `Pcirc_wnorm` at `A = H₁μ`,
`μ = embB B`, with `B = LⁿQ_n(U)(a₀A)` on the bonds of `PsetC` (`retBond_PsetC`, `B_eq_Bq`, and `QA = μ` on the retained
bonds). The numbers depend on `L` and `G` only. -/
theorem hcirc_at_minimiser (h : ℕ) (G' : GaugeGroup N) (hGc : IsClosed G'.mats) (hN : 1 ≤ N) (hh1 : 1 ≤ h) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (ΩD : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))),
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * Lattices.sp S.L S.k (n + 1)) → z ∈ ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 (oldSeq S n))) (B : Form1 N (nn (hS S) S.mT S.k n))
        (A : Form1 N (SequenceAverages.N0 (oldSeq S n)))
        (X : Pl (hS S) S.mT S.k n → Form1 N (SequenceAverages.N0 S))
        (w : Pl (hS S) S.mT S.k n → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (t' : ℝ),
      (∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) →
      (∀ c ∈ BlockFormDirichlet.retainedLayerBonds (oldSeq S n) ΩD,
        Qseq (oldSeq S n) (fun _ => True) logM U A c = embB S n B c) →
      (∀ μ x, ((U μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      (∀ i x, A i x ∈ G.lie) →
      (∀ p ∈ PsetC S n, ∀ x, w p x ∈ G'.carrier) →
      (∀ p ∈ PsetC S n, ∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z →
        RegionExpX (hS S) S.mT S.k n (U.gauge (w p)) (X p) t' κ z ∧ SFCov.QGood1 (hS S) S.mT S.k U n κ z) →
      (∀ p ∈ PsetC S n, ∀ q : Pl (hS S) S.mT S.k 0, wLoc (hS S) S.mT S.k n p q ≠ 0 →
        U.gauge (w p) q.1 q.2.2 = AverageHolo.moveC (RelativeAverage.oneC (N := N)) (X p) q.1 q.2.2 ∧
        U.gauge (w p) q.2.1 q.2.2 = AverageHolo.moveC (RelativeAverage.oneC (N := N)) (X p) q.2.1 q.2.2 ∧
        ‖X p q.1 q.2.2‖ ≤ t' * ((S.L : ℝ) ^ n)⁻¹ ∧ ‖X p q.2.1 q.2.2‖ ≤ t' * ((S.L : ℝ) ^ n)⁻¹) →
      0 ≤ t' → t' ≤ c →
      Pcirc S n (Vq (hS S) S.mT S.k U n) B / 2 ≤
        (81 / 64) * (pair2 (PairConcrete.aC (oldSeq S n)) (D1 (PairConcrete.aC (oldSeq S n)) U A)
          (D1 (PairConcrete.aC (oldSeq S n)) U A)).re + K * t' ^ 2 * wnorm (oldSeq S n) A := by
  obtain ⟨c, K, hc, hK, hpw⟩ := Pcirc_wnorm h G' hGc hN hh1
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hSh n hn hn4 hRM4 ΩD hΩD U B A X w t' hB0 hQA hU hA hw hyp4 hypQ ht0 htc
  have hBA : ∀ p ∈ PsetC S n, ∀ κ z, PlaqBond p.1 p.2.1 p.2.2 κ z →
      B κ z = Bq (hS S) S.mT S.k U n (((SequenceAverages.a0 S : ℝ) : ℂ) • A) κ z := by
    intro p hp κ z hb
    obtain ⟨hlay, hret⟩ := retBond_PsetC S hn hRM4 ΩD hΩD p hp κ z hb
    exact B_eq_Bq S hn U A B hB0 hlay (hQA _ hret)
  exact hpw S hSh n hn hn4 U A B X w t' hU (fun μ x => (hA μ x).1) hBA hw hyp4 hypQ ht0 htc

/-- The arithmetic of `eq:unit-pairs`: `b ≤ Λ(120·2P + 16Gs + δb)` gives `(1/(30Λ) − δ/30)b ≤ 8(P + Gs)`. -/
lemma hpairs_arith {b P Gs Λ δ : ℝ} (hΛ : 0 < Λ) (hGs : 0 ≤ Gs)
    (h : b ≤ Λ * (120 * (2 * P) + 16 * Gs + δ * b)) : (1 / (30 * Λ) - δ / 30) * b ≤ 8 * (P + Gs) := by
  have h1 : b ≤ Λ * (240 * (P + Gs)) + Λ * (δ * b) := by nlinarith
  have h2 : b / (30 * Λ) ≤ 8 * (P + Gs) + δ * b / 30 := by
    rw [div_le_iff₀ (by positivity)]
    have e : (8 * (P + Gs) + δ * b / 30) * (30 * Λ) = Λ * (240 * (P + Gs)) + Λ * (δ * b) := by ring
    rw [e]; exact h1
  have e2 : (1 / (30 * Λ) - δ / 30) * b = b / (30 * Λ) - δ * b / 30 := by ring
  rw [e2]; linarith

open Classical in
omit [NeZero N] in
/-- `B` vanishing off `𝖻(𝒪)`, its sum over all bonds is the sum over `𝖻(𝒪)`. -/
lemma sum_hs2_bO (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hB0 : ∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) :
    ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), hs2 (B b.1 b.2) =
      ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rfl
  · rw [hB0 b.1 b.2 hb]; simp [SFBounds.hs2_entries]

open Classical in
/-- **`eq:unit-pairs` in the form of the conclusion** (the `hpairs` of `unit_lattice_i_core`): from `pairs_sum` with
`V = M^n(U) = V^{ref}`, `‖A_c‖ ≤ a ≤ ε ≤ 1`, `(γ' − K₄ε)Σ_{𝖻(𝒪)} hs2 B ≤ 8(P_circ/2 + re𝐆^{(2)}(B))` with
`γ' = 1/(30·2¹⁷L¹⁶)` and `K₄ = 1024N C_err/30`. -/
theorem hpairs_of_pairs_sum (S : SeqDom) {n : ℕ} (V : Config N (nn (hS S) S.mT S.k n))
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB0 : ∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) {a ε : ℝ}
    (ha0 : 0 ≤ a) (haε : a ≤ ε) (hε1 : ε ≤ 1) (hGs : 0 ≤ (G2 S n V B).re)
    (hsum : ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
      2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16 *
        (120 * Pcirc S n V B + 16 * (G2 S n V B).re +
          1024 * N * Cerr (hS S) * a ^ 2 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), hs2 (B b.1 b.2))) :
    (1 / (30 * (2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)) - 1024 * N * Cerr (hS S) / 30 * ε) *
        ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
      8 * (Pcirc S n V B / 2 + (G2 S n V B).re) := by
  rw [sum_hs2_bO S n B hB0] at hsum
  set b := ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2)
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => hs2_nonneg _
  have hΛ : (0 : ℝ) < 2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16 := by positivity
  have hC : 0 ≤ Cerr (hS S) := by unfold Cerr Lr; positivity
  have h := hpairs_arith (b := b) (P := Pcirc S n V B / 2) hΛ hGs
    (δ := 1024 * N * Cerr (hS S) * a ^ 2) (by
      have e : 120 * (2 * (Pcirc S n V B / 2)) = 120 * Pcirc S n V B := by ring
      rw [e]; exact hsum)
  have ha2 : a ^ 2 ≤ ε := by nlinarith
  have hδ : 1024 * N * Cerr (hS S) * a ^ 2 / 30 ≤ 1024 * N * Cerr (hS S) / 30 * ε := by
    have : (0 : ℝ) ≤ 1024 * N * Cerr (hS S) / 30 := by positivity
    calc 1024 * N * Cerr (hS S) * a ^ 2 / 30 = 1024 * N * Cerr (hS S) / 30 * a ^ 2 := by ring
      _ ≤ 1024 * N * Cerr (hS S) / 30 * ε := mul_le_mul_of_nonneg_left ha2 this
  have hmono : (1 / (30 * (2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)) - 1024 * N * Cerr (hS S) / 30 * ε) * b ≤
      (1 / (30 * (2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)) - 1024 * N * Cerr (hS S) * a ^ 2 / 30) * b :=
    mul_le_mul_of_nonneg_right (by linarith) hb
  exact hmono.trans h

open Classical in
omit [NeZero N] in
/-- **The term of the current in the form of the conclusion** (the `hcur` of `unit_lattice_i_core`): from the bound of
`unit_current_le`, `|re(−2⟨H₁hC̃^{(2)}(B), J⟩)| ≤ 64N B₀ c (16L³/r₀²) ε Σ_{𝖻(𝒪)} hs2 B`. -/
lemma hcur_of_current (S : SeqDom) (n : ℕ) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hB0 : ∀ σ z, (σ, z) ∉ bO S n → B σ z = 0) {z : ℂ} {B₀ ε c r : ℝ} (hB₀ : 0 ≤ B₀) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hcur : ‖z‖ ≤ 4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r ^ 2 *
      (8 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2))) :
    |(-(2 * z)).re| ≤ (64 * N * B₀ * c * (16 * Lr (hS S) ^ 3 / r ^ 2)) * ε *
      ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) := by
  have h1 : |(-(2 * z)).re| ≤ 2 * ‖z‖ := by
    calc |(-(2 * z)).re| ≤ ‖-(2 * z)‖ := Complex.abs_re_le_norm _
      _ = 2 * ‖z‖ := by rw [norm_neg, norm_mul]; norm_num
  have h2 : ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2 ≤
      N * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) := by
    rw [← sum_hs2_bO S n B hB0, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => norm_sq_le_hs2 _
  have hK : 0 ≤ 16 * Lr (hS S) ^ 3 / r ^ 2 := by unfold Lr; positivity
  have h3 : 4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r ^ 2 *
      (8 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2)) ≤
      4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r ^ 2 *
      (8 * (N * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2)))) := by
    have h0 : 0 ≤ 4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 8)) h0
    linarith [this, show 4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r ^ 2 *
      (8 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2)) =
      4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r ^ 2) *
      (8 * ∑ b : Fin 4 × Site (nn (hS S) S.mT S.k n), ‖B b.1 b.2‖ ^ 2) by ring,
      show 4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r ^ 2 *
      (8 * (N * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2)))) =
      4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r ^ 2) *
      (8 * (N * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2))) by ring]
  calc |(-(2 * z)).re| ≤ 2 * ‖z‖ := h1
    _ ≤ 2 * (4 * B₀ * ε * c * (16 * Lr (hS S) ^ 3 / r ^ 2 *
      (8 * (N * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2))))) := by linarith
    _ = _ := by ring

omit [NeZero N] in
/-- **The small terms in the form of the conclusion** (the `hΔ` of `unit_lattice_i_core`): from bounds `‖⟨A, Δ'A⟩‖ ≤ k₁εa`
(`hessP_l2_le`) and `‖⟨A, Δ^{(2)}A⟩‖ ≤ k₂εa` (`vertex_l2_le` with the vertex constant `Bγ`, `γ = ε`). -/
lemma hΔ_of_bounds {z₁ z₂ : ℂ} {k₁ k₂ ε a : ℝ} (h₁ : ‖z₁‖ ≤ k₁ * ε * a) (h₂ : ‖z₂‖ ≤ k₂ * ε * a) :
    |z₁.re| + |z₂.re| ≤ (k₁ + k₂) * ε * a := by
  have e₁ := Complex.abs_re_le_norm z₁
  have e₂ := Complex.abs_re_le_norm z₂
  nlinarith

end RetainedUnit
end CoreLean

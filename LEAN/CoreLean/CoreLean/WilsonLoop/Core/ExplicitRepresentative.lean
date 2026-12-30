module

public import CoreLean.WilsonLoop.Core.SelfRepresentative
public import CoreLean.WilsonLoop.Core.CreatedFunction

/-!
# The pairs of the constructions in the spaces of the regular terms

Core, `lem:sets-in-spaces`: a pair of the sets `𝔈_j(X; ρ)` on an interior domain, whose gauge field is regular on a margin of the domain, is a representative of the space `𝔘^c_j(X; α₀, α₁)` over its
gauge field. `exists_joined_family` proves this for the new terms of a step; here the scale `j` and the sequence of domains of the setting are arbitrary, as an operation needs it for the terms of all
scales.

* `exists_explicit_rep`: the representative, with the form of the explicit conditions.
-/

@[expose] public section

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
open RetainedSmallField WalkFamilies WalkLocal

variable {N : ℕ} [NeZero N]

/-- **`lem:sets-in-spaces` at every scale**: a pair with the explicit conditions on an interior domain is, up to the second entry at the bonds which are not interior, a representative over its gauge
field, if this is regular on a margin of the domain. -/
theorem exists_explicit_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hc : G.carrier ≤ G.complexified)
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm c : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM →
      S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {P : PairData S N} {F : BaseForms N S} {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ}, P.j ≤ S.k → 4 * (S.L ^ P.j + 2) < SequenceAverages.N0 S → P.IsInterior →
      ExplicitConditions S G Q.βd P.Ω P.j P.X d ρ₀ ρ₁ CJ P.Ub P.J P.U F.A F.K F.ψ F.p → d P.j ≤ 1 → 0 ≤ ρ₀ P.j / CJ →
    ∀ {t α₀ α₁ : ℝ}, 0 < t → 0 < ρ₁ P.j → 20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + ρ₁ P.j) ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → ρ₁ P.j ≤ 1 / 512 → Crm * (t + ρ₁ P.j) ≤ α₀ → ρ₀ P.j / CJ ≤ α₀ → ρ₁ P.j ≤ α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    HasMargin hG S P.j P.X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k P.j) t P.U →
      PairSpaceRep Q P.j P.X α₀ α₁ α₀ (innerPair (restrictPair S P.X P.Ub P.J)) (restrictSupport S (RetainedSmallField.fineSet S P.X) P.U) (restrictForm S P.X F.A) := by
  obtain ⟨c₅, cdl, Crm, _, hc₅, hcdl, hCrm, -, hreg⟩ := regular_membership G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  obtain ⟨c, hc', hag⟩ := exists_agreeAt G hG hGc hconn R₀ P₀ hP₀
  refine ⟨c₅, cdl, Crm, c, hc₅, hcdl, hCrm, hc', ?_⟩
  rintro S Q hSL hSame hϱ hmc hm₁ hRM ⟨j, Ω, X, Ub, J, U⟩ F d ρ₀ ρ₁ CJ hj hN hint hE hd1 hρ₀ t α₀ α₁ ht hρ₁ n1 n2 n3 n4 n5 n6 n7 n8 n9 ⟨V, v1, v2, v3, v4⟩
  dsimp only at hj hN hE hd1 hρ₀ hρ₁ n2 n4 n5 n6 n7 v1 v2 v3 v4 ⊢
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hα₀ : 0 ≤ α₀ := hρ₀.trans n6
  -- the sequence with the domains `T` up to the scale `j` and empty domains above
  have h4 : ∀ i, 1 ≤ i → i < S.k → ((fullSeq S j hj).Ω i)ᶜ.Nonempty → ((fullSeq S j hj).Ω (i + 1)).Nonempty →
      ((27 * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k i < setDist ((fullSeq S j hj).Ω i)ᶜ ((fullSeq S j hj).Ω (i + 1)) := fun i _ _ h h' => by
    change ((if i ≤ j then univ else ∅ : Set (Tor (ellT S.L S.mT)))ᶜ).Nonempty at h
    change (if i + 1 ≤ j then univ else ∅ : Set (Tor (ellT S.L S.mT))).Nonempty at h'
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, compl_univ] at h
      exact absurd h not_nonempty_empty
    · rw [ite_eq_right (by omega)] at h'
      exact absurd h' not_nonempty_empty
  refine (hag S Q hSL hSame hϱ hmc 27 (by norm_num) (fullSeq S j hj).Ω (fullSeq S j hj).Ω_zero (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top (fullSeq S j hj).cubes h4 hj n8 n9 hα₀ (hρ₁.trans_le n7)
    le_rfl le_rfl X _ _ _).2 ?_
  have hmcM : Q.mc ≤ S.mM := by
    refine (Nat.pow_le_pow_iff_right (show 1 < S.L by omega)).1 (le_trans ?_ hmc)
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hUv : ∀ μ x, (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S X) →
      U μ x = supportedConfigValue S (RetainedSmallField.fineSet S X) (restrictSupport S (RetainedSmallField.fineSet S X) U) μ x := fun μ x hx =>
    (configValue_on S (restrictSupport S (RetainedSmallField.fineSet S X) U) hx).symm
  have hAv : ∀ μ x, (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S X) → formValue S X (restrictForm S X F.A) μ x = F.A μ x := fun μ x hx => formValue_on S (restrictForm S X F.A) hx
  refine (hreg (setDomains S 27 (by norm_num) (fullSeq S j hj).Ω (fullSeq S j hj).Ω_zero (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top (fullSeq S j hj).cubes h4)
    (PairSetting.changeDomains (S := S) 27 (by norm_num) (fullSeq S j hj).Ω (fullSeq S j hj).Ω_zero (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top (fullSeq S j hj).cubes h4 Q) hSL hSame hϱ (le_refl 27) hmcM hmc hm₁ hRM hj X
    (fun z _ => by change z ∈ (if j ≤ j then univ else ∅ : Set (Tor (ellT S.L S.mT))); rw [ite_eq_left le_rfl]; exact mem_univ z) (γ₀ := α₀) ht hρ₁ n1 n2 n3 n4
    (innerPair (restrictPair S X Ub J)) (restrictSupport S (RetainedSmallField.fineSet S X) U) (restrictForm S X F.A) V (fun μ x hx hx' => v2 μ x ⟨hx, hx'⟩)
    (HasMargin.baseFieldBounds (S := setDomains S 27 (by norm_num) (fullSeq S j hj).Ω (fullSeq S j hj).Ω_zero (fullSeq S j hj).Ω_succ (fullSeq S j hj).Ω_top (fullSeq S j hj).cubes h4) ht.le
      (fun i hi => ite_eq_right (by omega)) v3 v4)
    (fun b => v1 b.val.1 b.val.2 b.2) (fun b => hE.form_mem b.val.1 b.val.2 b.2) ?_ ?_ (fun b => ?_) ?_ fun b => hE.rep b.val.1 b.val.2 b.2).2 α₀ α₁ α₀ n5 n7 le_rfl
  · change sp S.L S.k j * sup1On S X (formValue S X (restrictForm S X F.A)) ≤ ρ₁ j
    refine (le_div_iff₀' hs).1 ((supOn_le_iff (div_nonneg hρ₁.le hs.le)).2 fun q hq => (le_div_iff₀' hs).2 ?_)
    rw [hAv q.1 q.2 hq]
    exact (hE.form_sup _ q.2 (hint.inLayer hq.1) q.1 hq).trans (mul_le_of_le_one_left hρ₁.le hd1)
  · change sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (RetainedSmallField.fineSet S X) (restrictSupport S (RetainedSmallField.fineSet S X) U)) (formValue S X (restrictForm S X F.A)) ≤ ρ₁ j
    refine (le_div_iff₀' (pow_pos hs 2)).1 ((supOn_le_iff (div_nonneg hρ₁.le (pow_pos hs 2).le)).2 fun q hq => (le_div_iff₀' (pow_pos hs 2)).2 ?_)
    have e : Transports.gradU (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S X) (restrictSupport S (RetainedSmallField.fineSet S X) U)) (formValue S X (restrictForm S X F.A)) (q.1, q.2.1) q.2.2 =
        Transports.gradU (aC S) U F.A (q.1, q.2.1) q.2.2 := by
      show Dfw _ _ q.1 (formValue S X (restrictForm S X F.A) q.2.1) q.2.2 = Dfw _ U q.1 (F.A q.2.1) q.2.2
      unfold Dfw
      rw [← hUv q.1 q.2.2 ⟨hq.1, hq.2.1⟩, hAv q.2.1 q.2.2 ⟨hq.1, hq.2.2.1⟩, hAv q.2.1 _ ⟨hq.2.1, hq.2.2.2⟩]
    exact (mul_le_mul_of_nonneg_left (congrArg norm e).le (pow_pos hs 2).le).trans ((hE.form_grad _ q.2.2 (hint.inLayer hq.1) q.1 q.2.1 hq).trans (mul_le_of_le_one_left hρ₁.le hd1))
  · show (if InnerBond b then _ else (0 : Matrix (Fin N) (Fin N) ℂ)) ∈ G.lieC
    split_ifs with hb
    · exact hE.second_mem hG hc hb
    · exact (G.lieCSubmodule hG).zero_mem
  · refine IsOfSize.changeDomains ⟨hα₀, F.K, F.ψ, F.p, ExplicitConditions.divergenceForms (hG := hG) (P := ⟨j, Ω, X, Ub, J, U⟩) hN hint hE hα₀ ((mul_le_of_le_one_left hρ₀ hd1).trans n6) hUv
      fun μ x hx => (formValue_on S (innerPair (restrictPair S X Ub J)).2 hx.1).trans (ite_eq_left hx)⟩

end CoreLean.WilsonLoop

end

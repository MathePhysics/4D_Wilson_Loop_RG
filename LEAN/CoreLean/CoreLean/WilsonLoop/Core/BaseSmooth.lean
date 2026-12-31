module

public import CoreLean.DA4
public import CoreLean.WilsonLoop.Core.BaseSmoothField
public import CoreLean.WilsonLoop.Core.CutoffForms
public import CoreLean.WilsonLoop.Core.LinearGauge
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Proof.CellSmooth

/-!
# A field over a smooth gauge field is smooth — Core `lem:base-smooth`

## Main results

* `base_smooth` gives a uniform constant and a representation in the original gauge.
* `IsBaseRep.isSmoothPair_cellBox` applies the result in the common unit of a chain
  on the cube of Core `lem:cell-smooth`.

## Main definitions and implementation

`BaseSmooth.Move` and `SecondEntryForms.HasBaseSize` use the real unit `a` of the lemma.
We ask for the bounds of individual summands, so that the separate estimates of
`def:local-divergence-form` suffice. We use only (S1), (S2) of the background, allowing
any second-entry representation, in particular `(0, 0, J(U^u))`.

The box condition `IsGeodesicallyConvexAt` is needed for the shortest paths. For a cube
which only lifts injectively, a shortest path across the complementary gap can leave
the cube. The cell boxes below have side less than half the period.

## References

Core `def:smooth-pair`, `lem:base-smooth`, `eq:divergence-difference`, `eq:base`,
`lem:covariance`, `prop:lower-scale-chain`.
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : Scales} {Q : Finset (Site S.size)}
  {j : ℕ} {a t τ τ' βd β' : ℝ} {U W : Config N S.size} {u : Site S.size → G.carrier}
  {A B J : Form1 N S.size} {F : SecondEntryForms N S.size}

/-- The field over `U` and the current of the result in Core `lem:base-smooth`.
The exponent of the first differences is `β_b = (1 + β_d) / 2`, as in `eq:base`. -/
structure BaseSmooth.Move (hG : G.LieInput) (Q : Finset (Site S.size)) (a βd τ : ℝ)
    (U : Config N S.size) (B : Form1 N S.size) (W : Config N S.size) : Prop where
  eq : EqOnBondsIn Q W (expMul (S.spacing 0 : ℂ) B U)
  mem : ∀ b ∈ bondsIn Q, B b.1 b.2 ∈ G.lieC
  norm_le : ∀ b ∈ bondsIn Q, ‖B b.1 b.2‖ ≤ τ / a
  grad : ∀ μ ν, BaseComponent U (fun x ↦ plaqCorners x μ ν ⊆ Q) a ((1 + βd) / 2) τ
    (Dfw (S.spacing 0 : ℂ) U μ (B ν))
  current_le : ∀ b ∈ innerBondsIn Q, ‖current (S.spacing 0 : ℂ) hG W b.1 b.2‖ ≤ τ / a ^ 3

/-- The five bounds of Core `def:local-divergence-form` in the unit of `lem:base-smooth`,
comparing each component at all pairs of sites in the cube where it exists. -/
structure SecondEntryForms.HasBaseSize (F : SecondEntryForms N S.size) (U : Config N S.size)
    (Q : Finset (Site S.size)) (a βd τ' : ℝ) : Prop where
  K : ∀ μ ν, BaseComponent U (fun x ↦ plaqCorners x μ ν ⊆ Q) a βd τ' (F.K μ ν)
  ψ : BaseComponent U (· ∈ Q) a βd τ' F.ψ
  p : ∀ b ∈ innerBondsIn Q, ‖F.p b.1 b.2‖ ≤ τ' / a ^ 3

/-- Gauge covariance of the move in Core `lem:base-smooth`, including the transported
increments and the actual current, by `lem:covariance`. -/
theorem BaseSmooth.Move.gauge (H : BaseSmooth.Move hG Q a βd τ U B W)
    (u : Site S.size → G.carrier) :
    BaseSmooth.Move hG Q a βd τ (U.gauge fun x ↦ u x) (AdF1 (fun x ↦ u x) B)
      (W.gauge fun x ↦ u x) where
  eq b hb := by rw [DirectAction.expMul_gauge', Config.gauge, Config.gauge, H.eq b hb]
  mem b hb := GaugeGroup.Ad_mem_lieC_of_mem (u _).2 (H.mem b hb)
  norm_le b hb := by rw [AdF1, G.opNorm_Ad (u _).2]; exact H.norm_le b hb
  grad μ ν := by
    have h := (H.grad μ ν).gauge u
    rw [← Dfw_gauge] at h
    exact h
  current_le b hb := by
    rw [current_gauge_of_mem_carrier _ hG W (fun x ↦ (u x).2), AdF1, G.opNorm_Ad (u _).2]
    exact H.current_le b hb

/-- Gauge covariance of the bounds of Core `lem:base-smooth` on the second entry. -/
theorem SecondEntryForms.HasBaseSize.gauge (H : F.HasBaseSize U Q a βd τ')
    (u : Site S.size → G.carrier) :
    (F.gauge fun x ↦ u x).HasBaseSize (U.gauge fun x ↦ u x) Q a βd τ' where
  K μ ν := (H.K μ ν).gauge u
  ψ := H.ψ.gauge u
  p b hb := by rw [gauge_p, AdF1, G.opNorm_Ad (u _).2]; exact H.p b hb

namespace BaseSmooth

/-- The scale identity in Core `lem:base-smooth`. It also covers `x = z`. -/
theorem holder_scale (ha : 0 < a) (j : ℕ) (t β : ℝ) (x z : Site S.size) :
    2 * (S.spacing j / a) ^ (2 + β) * t * ((d1 x z : ℝ) / S.L ^ j) ^ β =
      S.spacing j ^ 2 * (2 * (t / a ^ 2) * (S.spacing 0 * d1 x z / a) ^ β) := by
  have h := S.spacing_pos j
  have hL := pow_pos (Nat.cast_pos.mpr S.L_pos : (0 : ℝ) < S.L) j
  have e : S.spacing 0 * d1 x z / a =
      S.spacing j / a * ((d1 x z : ℝ) / S.L ^ j) := by
    rw [S.spacing_eq_pow_mul j]
    field_simp
  rw [e, Real.mul_rpow (by positivity) (by positivity), Real.rpow_add (by positivity),
    Real.rpow_two]
  ring

/-- Read (S1), (S2) of Core `def:smooth-pair` in the unit `a`. -/
theorem field_of_rep {q : PairOn N Q} (H : IsSmoothPairRep j βd (S.spacing j / a) t β' q u A F)
    (ha : 0 < a) : Field Q a β' t A := by
  have hj := S.spacing_pos j
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    have h := H.norm_A_le b hb
    rw [div_mul_eq_mul_div, mul_div_assoc] at h
    exact le_of_mul_le_mul_left h hj
  · intro x μ ν hx
    have h := H.norm_grad_le x μ ν hx
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc] at h
    have h' := le_of_mul_le_mul_left h (sq_pos_of_pos hj)
    linarith [norm_nonneg (Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x)]
  · intro x z μ ν hx hz _
    have h := H.norm_grad_sub_le x z μ ν hx hz
    rw [holder_scale ha] at h
    have h' := le_of_mul_le_mul_left h (sq_pos_of_pos hj)
    linarith [norm_nonneg (Dfw (S.spacing 0 : ℂ) 1 μ (A ν) z -
      Dfw (S.spacing 0 : ℂ) 1 μ (A ν) x)]

/-- The remainder after changing the divergence and gradient to the trivial background
(Core `lem:base-smooth`, `eq:divergence-difference`). -/
private theorem remainder_le [NeZero N] {J' : bondsIn Q → Matrix (Fin N) (Fin N) ℂ}
    (ha : 3 * S.spacing 0 ≤ a) (ht : t ≤ 1 / 16) (hτ : 0 ≤ τ')
    (he : ∀ b ∈ bondsIn Q, U b.1 b.2 = expU ((I * S.spacing 0) • A b.1 b.2))
    (hA : Field Q a β' t A) (hF : F.IsFormOf G (S.spacing 0 : ℂ) U Q J')
    (hs : F.HasBaseSize U Q a βd τ') (b) (hb : b ∈ innerBondsIn Q) :
    ‖(F.withConfig (S.spacing 0 : ℂ) 1 Q J').p b.1 b.2‖ ≤ 3 * (τ' / a ^ 3) := by
  have h₀ := S.spacing_pos 0
  have ha' : 0 < a := by linarith
  have hV : EqOnBondsIn Q U (expMul (S.spacing 0 : ℂ) A 1) := fun c hc ↦ by
    rw [he c hc, expMul_one_apply, mul_smul]
  have hsmall : S.spacing 0 * (t / a) ≤ 1 / 32 := (small ha ht).trans (by norm_num)
  have hD := norm_Ds2_expMul_sub_le h₀ (G' := A) (K := F.K) (μ := b.1) (x := b.2)
    (k := τ' / a ^ 2) hsmall (fun ν hν ↦ by
      obtain ⟨p, q, -, -⟩ := plaqCorners_subset_iff.1 (mem_innerBondsIn.1 hb ν hν).2
      exact hA.norm_le (ν, _) (mem_bondsIn.2 ⟨p, q⟩))
    (fun ν hν ↦ (hs.K ν b.1).norm_le _ (mem_innerBondsIn.1 hb ν hν).2)
  have hb' := innerBondsIn_subset_bondsIn Q hb
  have hB := hA.norm_le b hb'
  have hd : ‖D0 (S.spacing 0 : ℂ) U F.ψ b.1 b.2 - D0 (S.spacing 0 : ℂ) 1 F.ψ b.1 b.2‖ ≤
      8 * (t / a) * (τ' / a ^ 2) := by
    rw [D0, D0, Dfw_eq_add_efun (A := A) _ (he b hb'), add_sub_cancel_left]
    exact (SpaceStability.efun_bound h₀
      ((mul_le_mul_of_nonneg_left hB h₀.le).trans hsmall) _).trans
        (mul_le_mul (by gcongr) (hs.ψ.norm_le _ (mem_bondsIn.1 hb').2) (norm_nonneg _)
          (mul_nonneg (by norm_num) ((norm_nonneg _).trans hB)))
  rw [hF.withConfig_p hb, Ds2_congr _ hV _ hb]
  refine (norm_add₃_le).trans ((add_le_add (add_le_add (hs.p b hb) hD) hd).trans ?_)
  field_simp
  nlinarith

/-- Apply `lem:product` in the gauge of Core `lem:base-smooth`. -/
private theorem logarithm (hQ : IsGeodesicallyConvexAt Q a) (ha : 3 * S.spacing 0 ≤ a)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hs : t + τ ≤ 1 / 16)
    (hβ : β' ∈ Set.Icc (0 : ℝ) 1) (hle : β' ≤ (1 + βd) / 2)
    (hU : ∀ b ∈ bondsIn Q, U b.1 b.2 ∈ G.carrier)
    (he : ∀ b ∈ bondsIn Q, U b.1 b.2 = expU ((I * S.spacing 0) • A b.1 b.2))
    (hm : ∀ b ∈ bondsIn Q, A b.1 b.2 ∈ G.lieC) (hA : Field Q a β' t A)
    (H : Move hG Q a βd τ U B W) :
    ∃ C : Form1 N S.size, (∀ b ∈ bondsIn Q, C b.1 b.2 ∈ G.lieC) ∧
      (∀ b ∈ bondsIn Q, W b.1 b.2 = expU ((I * S.spacing 0) • C b.1 b.2)) ∧
      Field Q a β' (256 * (t + τ)) C := by
  have h₀ := S.spacing_pos 0
  have ha' : 0 < a := by linarith
  have hB := Field.of_covariant hQ ha (by linarith : t ≤ 1 / 16) hτ hβ hle hU he hA
    H.norm_le H.grad
  have h₁ := hB.mono ha' (le_add_of_nonneg_left ht)
  have h₂ := hA.mono ha' (le_add_of_nonneg_right hτ)
  have key {X : Matrix (Fin N) (Fin N) ℂ} (h : ‖X‖ ≤ (t + τ) / a) :
      S.spacing 0 * ‖X‖ < 1 / 4 :=
    ((mul_le_mul_of_nonneg_left h h₀.le).trans (small ha hs)).trans_lt (by norm_num)
  refine ⟨movedForm (S.spacing 0) B A, ?_, ?_,
    Field.movedForm G hQ ha ⟨add_nonneg ht hτ, hs⟩ hβ h₁ h₂⟩
  · intro b hb
    let V := G.lieCSubmodule hG
    refine V.smul_mem _ (psi_mem_lieC hG (V.smul_mem _ (H.mem b hb)) (V.smul_mem _ (hm b hb))
      ?_ ?_)
    · rw [norm_smul, norm_real, Real.norm_of_nonneg h₀.le]
      exact key (h₁.norm_le b hb)
    · rw [norm_smul, norm_real, Real.norm_of_nonneg h₀.le]
      exact key (h₂.norm_le b hb)
  · intro b hb
    rw [H.eq b hb, expMul, he b hb]
    exact (expU_inv_smul_psi h₀ (key (h₁.norm_le b hb)) (key (h₂.norm_le b hb))).symm

/-- Add the current of the moved field after changing the background on the remaining
forms (Core `lem:base-smooth`, "The second entry"). -/
private theorem second_entry [NeZero N] {C : Form1 N S.size}
    (ha : 3 * S.spacing 0 ≤ a) (ht : t ≤ 1 / 16) (hτ : 0 ≤ τ')
    (he : ∀ b ∈ bondsIn Q, U b.1 b.2 = expU ((I * S.spacing 0) • A b.1 b.2))
    (hm : ∀ b ∈ bondsIn Q, A b.1 b.2 ∈ G.lieC) (hA : Field Q a β' t A)
    (hC : ∀ b ∈ bondsIn Q, C b.1 b.2 ∈ G.lieC)
    (hW : ∀ b ∈ bondsIn Q, W b.1 b.2 = expU ((I * S.spacing 0) • C b.1 b.2))
    (H : Move hG Q a βd τ U B W)
    (hF : F.IsFormOf G (S.spacing 0 : ℂ) U Q fun b ↦
      J b.1.1 b.1.2 - current (S.spacing 0 : ℂ) hG W b.1.1 b.1.2)
    (hs : F.HasBaseSize U Q a βd τ') :
    ∃ F' : SecondEntryForms N S.size,
      (F'.IsFormOf G (S.spacing 0 : ℂ) 1 Q fun b ↦ J b.1.1 b.1.2) ∧
      F'.K = F.K ∧ F'.ψ = F.ψ ∧
      ∀ b ∈ innerBondsIn Q, ‖F'.p b.1 b.2‖ ≤ (3 * τ' + τ) / a ^ 3 := by
  have hU' : ∀ b ∈ bondsIn Q, U b.1 b.2 ∈ G.complexified := fun b hb ↦ by
    rw [he b hb]
    exact expU_I_mul_smul_mem_complexified hG _ (hm b hb)
  have hW' : ∀ b ∈ bondsIn Q, W b.1 b.2 ∈ G.complexified := fun b hb ↦ by
    rw [hW b hb]
    exact expU_I_mul_smul_mem_complexified hG _ (hC b hb)
  let R := current (S.spacing 0 : ℂ) hG W
  have hR : (SecondEntryForms.ofP R).IsFormOf G (S.spacing 0 : ℂ) 1 Q
      (fun b ↦ R b.1.1 b.1.2) :=
    SecondEntryForms.isFormOf_ofP (fun _ hb ↦ SecondEntryForms.Ds2_mem_of_mem_innerBondsIn hG
      (K := curv (S.spacing 0 : ℂ) hG W) hW' (fun _ _ _ _ ↦
        (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)) hb) (fun _ _ ↦ rfl)
  have hadd := (hF.withConfig hG hU' (U' := 1) (fun _ _ ↦ G.complexified.one_mem)).add hG hR
  refine ⟨F.withConfig (S.spacing 0 : ℂ) 1 Q (fun b ↦ J b.1.1 b.1.2 - R b.1.1 b.1.2) +
    .ofP R, ?_, ?_, ?_, ?_⟩
  · convert hadd using 1
    funext b
    exact (sub_add_cancel _ _).symm
  · simp
  · simp
  · intro b hb
    exact (norm_add_le _ _).trans ((add_le_add (remainder_le ha ht hτ he hA hF hs b hb)
      (H.current_le b hb)).trans_eq (by ring))

/-- Restore the powers of `h = a_j / a` in (S1)–(S4) of Core `def:smooth-pair`. -/
private theorem assemble {q : PairOn N Q} {C : Form1 N S.size}
    (hQ : IsGeodesicallyConvexAt Q a) (ha : 3 * S.spacing 0 ≤ a)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hτ : 0 < τ) (hτ' : 0 < τ') (hs : t + τ ≤ 1 / 16)
    (hd : βd ∈ Set.Icc (0 : ℝ) 1) (hβ : 0 ≤ β')
    (hU : ∀ b ∈ bondsIn Q, U b.1 b.2 ∈ G.carrier)
    (he : ∀ b ∈ bondsIn Q, U b.1 b.2 = expU ((I * S.spacing 0) • A b.1 b.2))
    (hA : Field Q a β' t A)
    (hC : ∀ b ∈ bondsIn Q, C b.1 b.2 ∈ G.lieC)
    (hw : ∀ b, (q.gauge fun x ↦ u x).U b = expU ((I * S.spacing 0) • C b.1.1 b.1.2))
    (hc : Field Q a β' (256 * (t + τ)) C)
    (hF : F.IsFormOf G (S.spacing 0 : ℂ) 1 Q (q.gauge fun x ↦ u x).J)
    (hK : ∀ μ ν, BaseComponent U (fun x ↦ plaqCorners x μ ν ⊆ Q) a βd τ' (F.K μ ν))
    (hψ : BaseComponent U (· ∈ Q) a βd τ' F.ψ)
    (hp : ∀ b ∈ innerBondsIn Q, ‖F.p b.1 b.2‖ ≤ (3 * τ' + τ) / a ^ 3) :
    IsSmoothPairRep j βd (S.spacing j / a) (1024 * (t + τ + τ')) β' q u C F := by
  have h₀ := S.spacing_pos 0
  have ha' : 0 < a := by linarith
  have hj := S.spacing_pos j
  have ht₀ := ht.1
  have ht' : t ≤ 1 / 16 := by linarith
  have hψ' (x) (hx : x ∈ Q) (z) (hz : z ∈ Q) :=
    hψ.plain (fun _ h ↦ h) hQ ha ht' hU he hA.norm_le hd le_rfl hx hz
  let m := 1024 * (t + τ + τ')
  have h₂ : 2 * τ' ≤ m := by unfold m; linarith
  have h₂' : τ' ≤ m := by linarith
  refine
    { A_mem := hC
      U_eq := hw
      isFormOf := hF
      norm_A_le := ?_
      norm_grad_le := ?_
      norm_grad_sub_le := ?_
      norm_K_add_norm_ψ_le := ?_
      norm_ψ_le := ?_
      norm_K_sub_add_norm_ψ_sub_le := ?_
      norm_ψ_sub_le := ?_
      norm_p_le := ?_ }
  · intro b hb
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hc.norm_le b hb).trans
      (div_le_div_of_nonneg_right (by linarith) ha'.le)) hj.le
  · intro x μ ν hx
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((hc.grad x μ ν hx).trans ?_) (sq_nonneg _)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro x z μ ν hx hz
    rw [holder_scale ha']
    refine mul_le_mul_of_nonneg_left ((hc.holder_all ha' hβ hx hz).trans ?_) (sq_nonneg _)
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith) (sq_nonneg _)) (by positivity)
  · intro x μ ν hx y hy
    rw [← mul_add, div_pow, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((add_le_add ((hK μ ν).norm_le x hx)
      (hψ.norm_le y hy)).trans ?_) (sq_nonneg _)
    rw [← add_div, ← two_mul]
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  · intro x hx
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hψ.norm_le x hx).trans
      (div_le_div_of_nonneg_right h₂' (sq_nonneg _))) (sq_nonneg _)
  · intro x z μ ν hx hz
    have h := (hK μ ν).plain (fun _ h ↦ (plaqCorners_subset_iff.1 h).1) hQ ha ht'
      hU he hA.norm_le hd le_rfl hx hz
    rw [← mul_add, holder_scale ha']
    refine mul_le_mul_of_nonneg_left ((add_le_add h (hψ' x (hx (mem_plaqCorners_self _ _ _))
      z (hz (mem_plaqCorners_self _ _ _)))).trans ?_) (sq_nonneg _)
    rw [← add_mul, ← mul_add, ← add_div, ← two_mul]
    gcongr
  · intro x hx z hz
    rw [holder_scale ha']
    exact mul_le_mul_of_nonneg_left ((hψ' x hx z hz).trans (by gcongr)) (sq_nonneg _)
  · intro b hb
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((hp b hb).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))) (by positivity)

end BaseSmooth

/-- **A field over a smooth gauge field is smooth** (Core `lem:base-smooth`).
The constant works for all lattices and all admissible exponents. The original
transformation `u` is retained. The local box condition ensures that the estimates along
shortest paths apply to every pair required by (S2) and (S3). -/
theorem base_smooth [NeZero N] (hG : G.LieInput) :
    ∃ C_bs : ℝ, 0 < C_bs ∧ ∀ {S : Scales} {Q : Finset (Site S.size)}
      {j : ℕ} {a t τ τ' βd β' : ℝ} {U W : Config N S.size} {u : Site S.size → G.carrier}
      {A B J : Form1 N S.size} {F₀ F : SecondEntryForms N S.size},
      j ∈ Set.Icc 1 S.k → S.spacing j ≤ a → IsGeodesicallyConvexAt Q a →
      t ∈ Set.Ioc (0 : ℝ) 1 → τ ∈ Set.Ioc (0 : ℝ) 1 → τ' ∈ Set.Ioc (0 : ℝ) 1 →
      t + τ ≤ 1 / 16 → βd ∈ Set.Ioc (0 : ℝ) 1 → β' ∈ Set.Ioc (0 : ℝ) βd →
      (∀ b ∈ bondsIn Q, U b.1 b.2 ∈ G.carrier) →
      IsSmoothPairRep j βd (S.spacing j / a) t β'
        (PairOn.ofCurrent (S.spacing 0 : ℂ) hG Q U) u A F₀ →
      BaseSmooth.Move hG Q a βd τ U B W →
      (F.IsFormOf G (S.spacing 0 : ℂ) U Q fun b ↦
        J b.1.1 b.1.2 - current (S.spacing 0 : ℂ) hG W b.1.1 b.1.2) →
      F.HasBaseSize U Q a βd τ' →
      ∃ (C : Form1 N S.size) (F' : SecondEntryForms N S.size),
        IsSmoothPairRep j βd (S.spacing j / a) (C_bs * (t + τ + τ')) β'
          (PairOn.ofConfig Q W J) u C F' := by
  refine ⟨1024, by norm_num, ?_⟩
  intro S Q j a t τ τ' βd β' U W u A B J F₀ F hj ha hQ ht hτ hτ' hs hd hβ hU H hW hF hsize
  have ha₀ : 3 * S.spacing 0 ≤ a := by
    refine le_trans ?_ ((S.spacing_monotone hj.1).trans ha)
    rw [S.spacing_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast S.three_le_L) (S.spacing_pos 0).le
  let v := fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)
  have hv : ∀ b ∈ bondsIn Q, U.gauge v b.1 b.2 ∈ G.carrier := fun b hb ↦
    G.carrier.mul_mem (G.carrier.mul_mem (u _).2 (hU b hb)) (G.carrier.inv_mem (u _).2)
  have he : ∀ b ∈ bondsIn Q, U.gauge v b.1 b.2 = expU ((I * S.spacing 0) • A b.1 b.2) :=
    fun b hb ↦ H.U_eq ⟨b, hb⟩
  have hA := BaseSmooth.field_of_rep H ((S.spacing_pos j).trans_le ha)
  obtain ⟨C, hC, hw, hc⟩ := BaseSmooth.logarithm hQ ha₀ ht.1.le hτ.1.le hs
    ⟨hβ.1.le, hβ.2.trans hd.2⟩ (by linarith [hβ.2, hd.2] : β' ≤ (1 + βd) / 2)
    hv he H.A_mem hA (hW.gauge u)
  have hf := hF.gauge (u := v) (fun x _ ↦ (u x).2)
  simp only [Ad_sub] at hf
  have hg : (F.gauge v).IsFormOf G (S.spacing 0 : ℂ) (U.gauge v) Q fun b ↦
      AdF1 v J b.1.1 b.1.2 - current (S.spacing 0 : ℂ) hG (W.gauge v) b.1.1 b.1.2 := by
    rw [current_gauge_of_mem_carrier _ hG W (u := v) (fun x ↦ (u x).2)]
    exact hf
  obtain ⟨F', hF', hK, hψ, hp⟩ := BaseSmooth.second_entry ha₀
    (by linarith [hτ.1] : t ≤ 1 / 16) hτ'.1.le he H.A_mem hA hC hw (hW.gauge u) hg
    (hsize.gauge u)
  exact ⟨C, F', BaseSmooth.assemble hQ ha₀ ht hτ.1 hτ'.1 hs ⟨hd.1.le, hd.2⟩ hβ.1.le hv he hA
    hC (fun b ↦ hw b b.2) hc hF' (by rw [hK]; exact (hsize.gauge u).K)
    (by rw [hψ]; exact (hsize.gauge u).ψ) hp⟩

/-! ### The cube of a cell -/

variable {c : Site S.size} {ρ i : ℕ}

/-- The cube of `lem:cell-smooth` satisfies the box condition of `lem:base-smooth`
when its side is less than half the period. -/
theorem CubeGrid.isGeodesicallyConvexAt_cellBox (π : CubeGrid S.size) (b : π.Idx)
    (D : ℕ) (h : 4 * ((D + 2) * π.side) < S.size) (a : ℝ) :
    IsGeodesicallyConvexAt (π.cellBox b D) a :=
  isGeodesicallyConvexAt_siteBox _ h a

/-- In a small cube the box of two cells stays inside the cube, so the restriction
on the pairs in `def:local-divergence-form` costs nothing. -/
private theorem cell_hull {x z : Site S.size} {O : Set (Fin 4 → ℤ)}
    (hρ : 4 * ρ < S.size) (hc : ∀ o ∈ O, ∀ ν, o ν ∈ Set.Icc 0 2)
    (hx : x ∈ siteBox c ρ) (hz : z ∈ siteBox c ρ)
    (h : ∀ y ∈ O, ofs x y ∈ siteBox c ρ) (h' : ∀ y ∈ O, ofs z y ∈ siteBox c ρ)
    (w) (hw : w ∈ boxHull (O ∪ (displacement x z +ᵥ O))) : ofs x w ∈ siteBox c ρ := by
  refine mem_siteBox.2 (Finset.sup_le fun ν _ ↦ ?_)
  let X (p : Site S.size) := (p ν - c ν).valMinAbs
  have bound {p : Site S.size} (hp : p ∈ siteBox c ρ) : (X p).natAbs ≤ ρ :=
    (cd_le_dinf p c ν).trans (mem_siteBox.1 hp)
  have hx' := bound hx
  have hz' := bound hz
  have cast (p : Site S.size) (y : Fin 4 → ℤ) :
      ((X p + y ν : ℤ) : ZMod S.size) = ofs p y ν - c ν := by
    simp only [X, ofs, Int.cast_add, ZMod.coe_valMinAbs, Pi.add_apply]
    ring
  have shift {p : Site S.size} (hp : p ∈ siteBox c ρ) {y : Fin 4 → ℤ} (hy : y ∈ O)
      (hpy : ofs p y ∈ siteBox c ρ) : (X p + y ν).natAbs ≤ ρ := by
    have hn := S.four_mul_pow_lt_size (Nat.zero_le S.k)
    rw [pow_zero] at hn
    obtain ⟨hl, hu⟩ := hc y hy ν
    have := bound hp
    have hb := bound hpy
    have e : X p + y ν = X (ofs p y) := by
      apply (ZMod.intCast_eq_intCast_iff_of_abs_sub_lt (n := S.size)
        (by rw [abs_lt]; constructor <;> omega)).mp
      rw [cast, show X (ofs p y) = (ofs p y ν - c ν).valMinAbs by rfl, ZMod.coe_valMinAbs]
    rwa [e]
  have hd : displacement x z ν = X z - X x := by
    have e : z ν - x ν = ((X z - X x : ℤ) : ZMod S.size) := by
      simp only [X, Int.cast_sub, ZMod.coe_valMinAbs]
      ring
    rw [displacement, e, ZMod.valMinAbs_intCast_of_two_mul_abs_lt (by
      rw [mul_comm, ← abs_two (α := ℤ), ← abs_mul, abs_lt]; constructor <;> omega)]
  have key (y) (hy : y ∈ O ∪ (displacement x z +ᵥ O)) : (X x + y ν).natAbs ≤ ρ := by
    rcases hy with h₁ | ⟨u, hu, rfl⟩
    · exact shift hx h₁ (h y h₁)
    · change (X x + (displacement x z + u) ν).natAbs ≤ ρ
      rw [Pi.add_apply, hd]
      have := shift hz hu (h' u hu)
      omega
  obtain ⟨l, hl, r, hr, h₁, h₂⟩ := hw ν
  have := key l hl
  have := key r hr
  rw [← cast]
  exact (cd_intCast_le _).trans (by omega)

/-- On a cube of side less than half the torus, the five numbers of
`def:local-divergence-form` supply the component bounds of `lem:base-smooth`. -/
theorem SecondEntryForms.IsOfSizeOn.hasBaseSize (hρ : 4 * ρ < S.size)
    (H : F.IsOfSizeOn U (siteBox c ρ) (siteBox c ρ) i βd τ') :
    F.HasBaseSize U (siteBox c ρ) (S.spacing i) βd τ' := by
  have hi := S.spacing_pos i
  have h₀ := S.spacing_pos 0
  have scale (x z : Site S.size) (hd : S.spacing 0 * d1 x z ≤ S.spacing i) :
      d1 x z ≤ S.L ^ i ∧ S.spacing 0 * d1 x z / S.spacing i = (d1 x z : ℝ) / ↑(S.L ^ i) := by
    rw [S.spacing_eq_pow_mul i, mul_comm] at hd
    refine ⟨by exact_mod_cast le_of_mul_le_mul_right hd h₀, ?_⟩
    rw [S.spacing_eq_pow_mul i, Nat.cast_pow, mul_comm, mul_div_mul_right _ _ h₀.ne']
  have pl {x : Site S.size} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ siteBox c ρ) :
      ∀ o ∈ plaqCell μ ν, ofs x o ∈ siteBox c ρ := by
    obtain ⟨p, q, r, s⟩ := plaqCorners_subset_iff.1 hp
    rintro o (rfl | rfl | rfl | ho)
    · rwa [ofs_zero]
    · rwa [← GridMaps.add_unit_eq_ofs]
    · rwa [← GridMaps.add_unit_eq_ofs]
    · obtain rfl := ho
      rwa [ofs_add_single, ← GridMaps.add_unit_eq_ofs, one_smul]
  refine ⟨fun μ ν ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact fun x hx ↦ (le_div_iff₀' (by positivity)).2
      (H.K_le x (plaqCorners_subset_iff.1 hx).1 _ _ hx)
  · intro x z hx hz h0 hd γ hγ
    have hx' := (plaqCorners_subset_iff.1 hx).1
    have hz' := (plaqCorners_subset_iff.1 hz).1
    rw [(scale x z hd).2]
    exact H.K_holder (μ, ν) x z γ hx' hz' hγ h0 (scale x z hd).1
      (cell_hull hρ (fun _ ho ↦ mem_Icc_of_mem_plaqCell ho) hx' hz' (pl hx) (pl hz))
  · exact fun x hx ↦ (le_div_iff₀' (by positivity)).2 (H.ψ_le x hx hx)
  · intro x z hx hz h0 hd γ hγ
    rw [(scale x z hd).2]
    exact H.ψ_holder () x z γ hx hz hγ h0 (scale x z hd).1
      (cell_hull hρ (fun _ ho ↦ mem_Icc_of_mem_siteCell ho) hx hz
        (by rintro y ⟨⟩; rwa [ofs_zero]) (by rintro y ⟨⟩; rwa [ofs_zero]))
  · exact fun b hb ↦ (le_div_iff₀' (by positivity)).2
      (H.p_le b hb (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)).1)

namespace IsBaseRep

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  {𝔖 : LocalisedSetting he R he' R'}

/-- The field of `eq:base` is a shift with zero scalar component in any common unit
no larger than the local spacings (Core `prop:lower-scale-chain`). -/
theorem isShiftOfSize (H : IsBaseRep 𝔖 hG βd τ U B W) (hτ : 0 ≤ τ) (hd : 0 ≤ βd)
    (hQ : Q ⊆ 𝔖.Y) (hi : ∀ x ∈ Q, i ≤ 𝔖.D'.toDomSeq.sc x) :
    IsShiftOfSize S U Q i ((1 + βd) / 2) τ B 0 := by
  have ha := S.spacing_pos i
  have ha' (x) (hx : x ∈ Q) : S.spacing i ≤ 𝔖.D.spacingAt x :=
    S.spacing_monotone ((hi x hx).trans (𝔖.sc_le x))
  refine ⟨?_, ?_, ?_, ?_, HolderBoundOn.zero (by positivity), ?_⟩
  · intro b hb
    have hx := (mem_bondsIn.1 hb).1
    exact (mul_le_mul_of_nonneg_right (ha' _ hx) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le _).trans (H.unitNorm_le _ (hQ hx)))
  · intro x hx μ ν _
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (ha' x hx) 2)
      (norm_nonneg _)).trans ((sq_mul_norm_gradU_le_unitNorm (𝔖.D.spacingAt_pos _).le
        (μ, ν)).trans (H.unitNorm_le _ (hQ hx)))
  · refine HolderBoundOn.of_forall_mem fun x hx ↦ ⟨{x}, by simp, ?_⟩
    have h := H.holderBoundOn (hQ hx) (fun p ↦ plaqCell p.1 p.2)
    have hle : S.spacing i ^ 2 ≤ 𝔖.D.spacingAt x * 𝔖.D'.spacingAt x := by
      rw [sq]
      exact mul_le_mul (ha' x hx) (S.spacing_monotone (hi x hx)) ha.le (𝔖.D.spacingAt_pos x).le
    exact ((h.mono_const (div_le_div_of_nonneg_left hτ (by positivity) hle)).of_scale_le
      (by positivity) (by positivity) (pow_pos S.L_pos i)
      (Nat.pow_le_pow_right S.L_pos (hi x hx))).mono (hQ.trans 𝔖.Y_subset_X) (by rfl)
  · intro x _ _
    simpa using hτ
  · intro b _ _
    simpa using hτ

/-- The chain supplies all the field and current hypotheses of Core `lem:base-smooth`
on a small cube, using the exponent `β_b` of `eq:base`. -/
theorem baseSmoothMove (H : IsBaseRep 𝔖 hG βd τ U B W) (hτ : 0 ≤ τ) (hd : 0 ≤ βd)
    (hρ : 4 * ρ < S.size) (hQ : siteBox c ρ ⊆ 𝔖.Y)
    (hi : ∀ x ∈ siteBox c ρ, i ≤ 𝔖.D'.toDomSeq.sc x) :
    BaseSmooth.Move hG (siteBox c ρ) (S.spacing i) βd τ U B W := by
  have h := H.isShiftOfSize hτ hd hQ hi
  have hX := hQ.trans 𝔖.Y_subset_X
  have ha := S.spacing_pos i
  refine
    { eq := H.eq.mono hX
      mem := fun b hb ↦ H.form_mem b (bondsIn_mono hX hb)
      norm_le := fun b hb ↦ (le_div_iff₀' ha).2 (h.A_le b hb)
      grad := (h.forms.hasBaseSize hρ).K
      current_le := ?_ }
  intro b hb
  have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)).1
  rw [le_div_iff₀' (by positivity)]
  exact (mul_le_mul (pow_le_pow_left₀ ha.le (S.spacing_monotone (hi _ hx)) 3)
    (norm_le_pi_norm (fun μ ↦ current (S.spacing 0 : ℂ) hG W μ b.2) b.1)
    (norm_nonneg _) (pow_nonneg (𝔖.D'.spacingAt_pos _).le _)).trans (H.current_le _ (hQ hx))

/-- **Smoothness on the cube of a cell of the chain** (Core `prop:lower-scale-chain`,
"The smoothness of the pairs"). This is the application of `lem:base-smooth` to
`eq:base` with the five numbers of `def:local-divergence-form` at scale `i`. -/
theorem isSmoothPair_cellBox [NeZero N] (hG : G.LieInput) :
    ∃ C_bs : ℝ, 0 < C_bs ∧ ∀ {S : Scales} (π : CubeGrid S.size) (b : π.Idx) (D : ℕ)
      {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
      {𝔖 : LocalisedSetting he R he' R'} {i j : ℕ} {t τ τ' βd β' : ℝ}
      {U W : Config N S.size} {u : Site S.size → G.carrier}
      {A B J : Form1 N S.size} {F₀ F : SecondEntryForms N S.size},
      let Q := π.cellBox b D
      4 * ((D + 2) * π.side) < S.size → Q ⊆ 𝔖.Y → (∀ x ∈ Q, i ≤ 𝔖.D'.toDomSeq.sc x) →
      j ∈ Set.Icc 1 S.k → j ≤ i →
      t ∈ Set.Ioc (0 : ℝ) 1 → τ ∈ Set.Ioc (0 : ℝ) 1 → τ' ∈ Set.Ioc (0 : ℝ) 1 →
      t + τ ≤ 1 / 16 → βd ∈ Set.Ioc (0 : ℝ) 1 → β' ∈ Set.Ioc (0 : ℝ) βd →
      (∀ p ∈ bondsIn Q, U p.1 p.2 ∈ G.carrier) →
      IsSmoothPairRep j βd (S.spacing j / S.spacing i) t β'
        (PairOn.ofCurrent (S.spacing 0 : ℂ) hG Q U) u A F₀ →
      IsBaseRep 𝔖 hG βd τ U B W →
      (F.IsFormOf G (S.spacing 0 : ℂ) U Q fun p ↦
        J p.1.1 p.1.2 - current (S.spacing 0 : ℂ) hG W p.1.1 p.1.2) →
      F.IsOfSizeOn U Q Q i βd τ' →
      IsSmoothPair G j βd (S.spacing j / S.spacing i) (C_bs * (t + τ + τ')) β'
        (PairOn.ofConfig Q W J) := by
  obtain ⟨C, hC, h⟩ := base_smooth hG
  refine ⟨C, hC, ?_⟩
  intro S π b D e e' he he' R R' 𝔖 i j t τ τ' βd β' U W u A B J F₀ F Q hρ hQ hi hj hji
    ht hτ hτ' hs hd hβ hU H hW hF hsize
  exact ⟨u, h hj (S.spacing_monotone hji) (π.isGeodesicallyConvexAt_cellBox b D hρ _)
    ht hτ hτ' hs hd hβ hU H (hW.baseSmoothMove hτ.1.le hd.1.le hρ hQ hi) hF
    (hsize.hasBaseSize hρ)⟩

end IsBaseRep

-- On every small cube the hypotheses of `lem:base-smooth` hold at the identity,
-- including at the threshold t = τ = 1/32.
example [NeZero N] (hG : G.LieInput) (hρ : 4 * ρ < S.size) (ha : S.spacing j ≤ a)
    (βd β' : ℝ) :
    let Q := siteBox c ρ
    IsGeodesicallyConvexAt Q a ∧
    IsSmoothPairRep (G := G) j βd (S.spacing j / a) (1 / 32) β'
      (PairOn.ofCurrent (S.spacing 0 : ℂ) hG Q 1) 1 0 0 ∧
    BaseSmooth.Move hG Q a βd (1 / 32) 1 0 1 ∧
    (0 : SecondEntryForms N S.size).IsFormOf G (S.spacing 0 : ℂ) 1 Q 0 ∧
    (0 : SecondEntryForms N S.size).HasBaseSize 1 Q a βd (1 / 32) := by
  have hj := S.spacing_pos j
  have ha' := hj.trans_le ha
  have h₀ := S.spacing_pos 0
  have zero (P : Site S.size → Prop) (b : ℝ) : BaseComponent (1 : Config N S.size) P a b
      (1 / 32) 0 := by
    constructor
    · intro x _
      simpa using by positivity
    · intro x z _ _ _ _ γ _
      simpa [Ad] using by positivity
  refine ⟨isGeodesicallyConvexAt_siteBox _ hρ _, ?_, ?_, SecondEntryForms.isFormOf_zero _ _ _ _,
    ⟨fun _ _ ↦ zero _ _, zero _ _, fun b _ ↦ by simpa using by positivity⟩⟩
  · rw [PairOn.ofCurrent_one]
    exact IsSmoothPairRep.trivial G (by positivity) (by norm_num)
  · refine ⟨fun b _ ↦ by ext1; simp [expMul], fun _ _ ↦ (G.lieCSubmodule hG).zero_mem,
      fun _ _ ↦ by simpa using by positivity, ?_, fun _ _ ↦ by
        rw [current_one]; simpa using by positivity⟩
    intro μ ν
    have e : Dfw (S.spacing 0 : ℂ) 1 μ ((0 : Form1 N S.size) ν) = 0 := by
      funext x
      simp [Dfw, Ad]
    rw [e]
    exact zero _ _

end CoreLean.WilsonLoop

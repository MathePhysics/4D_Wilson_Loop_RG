module

public import CoreLean.BlockInverseInst

@[expose] public section

/-! # `lem:block-inverse-walks`(i), (ii) for the shifted local operator

* `Γsh_spec` (i): at a pair admissible for `𝔔_u` on `□̃^{32L}`, with the data of `block_extension`, `F_□ + 1 − 1_□` is
  invertible and `Γ_□ = gamOf S_□ F_□` is the inverse of `F_□` on `S_□` with the entries
  `≤ √Na_c^{-3}a_{c'}(2/γ_b)e^{-θd}` (`local_inverse_at`, `Fsh_eq_split`, `gamOf_eq`).
* `gam_inst` (ii): given (i) at every admissible pair, `h̄_□Γ_□h̄_□` and `Γ_□h̄_□` with the walks `((□, R_X))` form families
  (`gam_family`): `Γ_□` is local (W2 of the terms of `I_□`), holomorphic (`trunc_analytic`, `gamOf_analyticAt`), and
  covariant (`trunc_cov`, and the inverse is unique: `gamOf_eq` at `Φ^u` with `Ad_uΓ_□(Φ)Ad_u^{-1}`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

lemma hMul_one : hMul (N := N) (S := S) (fun _ => (1 : ℝ)) = ContinuousLinearMap.id ℂ _ := by
  ext1 f
  funext c
  rw [hMul_apply]
  simp

lemma restr_idem' (T : Set (LBond S)) (f : LBond S → Mat) :
    restrBonds (N := N) T (restrBonds T f) = restrBonds T f := by
  rw [← ContinuousLinearMap.comp_apply, restr_idem]

/-- **(i) at a given pair**, for the shifted local operator in the form of `lem:parametrix-walks`. -/
theorem Γsh_spec (hD : GridDirichlet S hM hR ΩD) {RW : ℕ} (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (hWide : WideDom S (S.ef ⁻¹' ΩD))
    {L₀ : ℕ} (P : RetainedPropagatorCorollaryParameters L₀) {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)
    (B : Form1 N (SequenceAverages.N0 S)) {α₁ a θc CQ κ γb CT₀ CP CT : ℝ}
    (chart : RetainedDivergenceOperatorChartAt (S := retainedBaseReblock S m hm hC) hG P ΩD 1 B 0 α₁ a θc CQ κ γb
      CT₀ CP CT)
    (hγb : 0 < γb) (hrate : 0 < P.rate) (ccube : ℝ) {CY δY : ℝ} (hCY : 0 ≤ CY) (hδY : 0 < δY)
    {I : Type} {ωY : I → RWalk hD RW} {bY : I → ℝ} {KY : I → Quad S N → Dat}
    (hY : IsWalkFamily G (dataKind S) (dataKind S) (Qu (hM := hM) (hR := hR) G ccube) CY 2 δY ωY bY KY)
    (hrad : ∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 = 0) (hindep : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ')
    (hadm₀ : Admissible hD RW (Qu (hM := hM) (hR := hR) G ccube) Set.univ
      (Quad.ofPair (AverageHolo.moveC 1 B) 0))
    (hexp₀ : IsWalkExpansion KY (Quad.ofPair (AverageHolo.moveC 1 B) 0)
      (yop S hG (S.ef ⁻¹' ΩD) (AverageHolo.moveC 1 B)))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ₀' : θ₀ ≤ δY / 2 / 2) (hθ₀16 : θ₀ ≤ P.rate / 16)
    (hr1 : S.toContSeq.r1 (1 / 2) (P.rate / 8 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr1' : S.toContSeq.r1 (1 / 2) (δY / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : 4 * S.toContSeq.c1 (1 / 2) (δY / 2) * (Real.sqrt N * ((S.L : ℝ) ^ 7 * (countND RW * CY *
      Real.exp (-(11 * δY * (S.L : ℝ) ^ S.mM))))) ≤ γb / 8)
    (Φ : Quad S N) (hΦ : Admissible hD RW (Qu (hM := hM) (hR := hR) G ccube) (enl q (32 * S.L)) Φ)
    (v : Site (SequenceAverages.N0 S) → GLN) (hv : ∀ x, v x ∈ G.carrier) (hvc : ∀ x, v x ∈ G.complexified)
    (hB : ∀ μ x, x ∈ enl q (32 * S.L) → x + unit _ μ ∈ enl q (32 * S.L) →
      AverageHolo.moveC 1 B μ x = Φ.U.gauge v μ x) :
    let T := sBonds (sq0 (ΩD := ΩD) q)
    let F := Fsh hD RW hG γb KY ωY q Φ
    let Γ := Γsh hD RW hG γb KY ωY q Φ
    let θ := min θ₀ (min (P.rate / 8 / 2)
      (γb * (P.rate / 8) / (6 * (max κ 1 + γb) * (4 * S.toContSeq.c1 (1 / 2) (P.rate / 8 / 2)))))
    IsUnit (F + compRestr T) ∧ F.comp Γ = restrBonds T ∧ Γ.comp F = restrBonds T ∧ Γ.comp (restrBonds T) = Γ ∧
      (restrBonds T).comp Γ = Γ ∧ ∀ (c c' : LBond S), c ∈ T → c' ∈ T → ∀ Z : Mat, ‖entry Γ c c' Z‖ ≤
        Real.sqrt N * ((c.ac ^ 3)⁻¹ * c'.ac) *
          (2 / γb * Real.exp (-(θ * dB S (layerInitialCenter c) (layerInitialCenter c')))) * ‖Z‖ := by
  intro T F Γ θ
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R := by exact_mod_cast hsep
  obtain ⟨Γ₀, h1, h2, h3, h4, h5⟩ := local_inverse_at hG hD hsep hRM2 hn hWide P hm hC B chart hγb hrate ccube
    hCY hδY hY hrad hindep hadm₀ hexp₀ hq hθ₀ hθ₀' hθ₀16 hr1 hr1' hsmall Φ hΦ v hv hvc hB
  have hsum := trunc_summable hRM hδY.le hY {ι | (ωY ι).X ⊆ enl q (32 * S.L)} (enl q (32 * S.L))
    (fun ι h => h) Φ hΦ
  have hF : F = (restrBonds T).comp
      (((∑' t : ↥{ι : I | (ωY ι).X ⊆ enl q (32 * S.L)}, KY t.1 Φ) + zsum hG γb hD).comp (restrBonds T)) :=
    Fsh_eq_split hG γb hsepR KY ωY hq Φ hsum
  have hFl : (restrBonds T).comp F = F := by
    rw [hF, ← ContinuousLinearMap.comp_assoc, restr_idem]
  have hFr : F.comp (restrBonds T) = F := by
    rw [hF, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, restr_idem]
  rw [← hF] at h1 h2
  obtain ⟨hu, hΓ⟩ := gamOf_eq T F Γ₀ hFl hFr h1 h2 h3 h4
  have hΓ' : Γ = Γ₀ := hΓ
  rw [hΓ']
  exact ⟨hu, h1, h2, h3, h4, h5⟩

/-- **(ii)**: the families `h̄_□Γ_□h̄_□` and `Γ_□h̄_□` (the operators `hMul h̄_□` are the `hOp` of `lem:parametrix-walks`). -/
theorem gam_inst (hD : GridDirichlet S hM hR ΩD) {RW RX : ℕ} (hRX : 32 * S.L ≤ RX)
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (h𝔔 : IsLocalDomains G 𝔔) (m : ℝ)
    {CY δY : ℝ} (hδY : 0 ≤ δY) {CZ : ℝ} {I : Type} {ωY : I → RWalk hD RW} {bY : I → ℝ} {KY : I → Quad S N → Dat}
    (hA : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (CY + CZ) 2 δY (Awalk hD RW ωY)
      (Sum.elim bY (fun _ => CZ)) (Aterm hD hG m KY))
    {Cent θ : ℝ} (hCent : 0 ≤ Cent) (hθ : 0 ≤ θ)
    (hspec : ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
      IsUnit (Fsh hD RW hG m KY ωY q Φ + compRestr (sBonds (sq0 (ΩD := ΩD) q))) ∧
      (Fsh hD RW hG m KY ωY q Φ).comp (Γsh hD RW hG m KY ωY q Φ) = restrBonds (sBonds (sq0 (ΩD := ΩD) q)) ∧
      (Γsh hD RW hG m KY ωY q Φ).comp (Fsh hD RW hG m KY ωY q Φ) = restrBonds (sBonds (sq0 (ΩD := ΩD) q)) ∧
      (Γsh hD RW hG m KY ωY q Φ).comp (restrBonds (sBonds (sq0 (ΩD := ΩD) q))) = Γsh hD RW hG m KY ωY q Φ ∧
      (restrBonds (sBonds (sq0 (ΩD := ΩD) q))).comp (Γsh hD RW hG m KY ωY q Φ) = Γsh hD RW hG m KY ωY q Φ ∧
      ∀ c c' Z, c ∈ sBonds (sq0 (ΩD := ΩD) q) → c' ∈ sBonds (sq0 (ΩD := ΩD) q) →
        ‖entry (Γsh hD RW hG m KY ωY q Φ) c c' Z‖ ≤
          Cent * vectorBlockSpacing S (cm c) ^ (-2 : ℤ) * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖)
    (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (ω₁ : DCube hD → RWalk hD RW) (hω₁ : ∀ q, (ω₁ q).cubes = [(q.1, RX)]) :
    let hbar := fun (q : Cube S hM hR) (c : LBond S) => hWDir S hM hR hD q (cm c)
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent) (-2) θ ω₁ (fun _ => 8 * Cent)
        (fun q Φ => (hMul (hbar q.1)).comp ((Γsh hD RW hG m KY ωY q.1 Φ).comp (hMul (hbar q.1)))) ∧
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent) (-2) θ ω₁ (fun _ => 8 * Cent)
        (fun q Φ => (Γsh hD RW hG m KY ωY q.1 Φ).comp (hMul (hbar q.1))) := by
  intro hbar
  have h32 : ∀ q : Cube S hM hR, enl q (32 * S.L) ⊆ enl q (RX + 9) := fun q => CoreLean.WalkFamilies.enl_mono q (by omega)
  have hsX : ∀ q : Cube S hM hR, ∀ ι ∈ Isq hD RW ωY q, (Awalk hD RW ωY ι).X ⊆ enl q (RX + 9) :=
    fun q ι h => (show (Awalk hD RW ωY ι).X ⊆ enl q (32 * S.L) from h).trans (h32 q)
  have hbar1 : ∀ q c, |hbar q c| ≤ 1 := fun q c => by
    have h := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S (cm c))
    have h' : 0 ≤ hWDir S hM hR hD q (cm c) ∧ hWDir S hM hR hD q (cm c) ≤ 1 := h
    rw [abs_of_nonneg h'.1]
    exact h'.2
  have hone : ∀ (q : Cube S hM hR) (c : LBond S), |(fun _ _ => (1 : ℝ)) q c| ≤ 1 := fun _ _ => by simp
  -- locality
  have hloc : ∀ q Φ Φ', Φ.EqOn Φ' (enl q (RX + 9)) → Γsh hD RW hG m KY ωY q Φ = Γsh hD RW hG m KY ωY q Φ' := by
    intro q Φ Φ' h
    unfold Γsh Fsh
    congr 3
    exact tsum_congr fun ι => hA.local_quad ι.1 Φ Φ' (h.mono (hsX q ι.1 ι.2))
  -- holomorphy
  have hholo : ∀ q (U : Config N (SequenceAverages.N0 S))
      (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S))
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
      (toDomainsDirichlet S hM hR hD).InD q → (∀ w, LieCQuad G (v + φ w)) →
      Admissible hD RW 𝔔 (enl q (RX + 9)) (Quad.move U v) →
      AnalyticAt ℂ (fun w => Γsh hD RW hG m KY ωY q (Quad.move U (v + φ w))) 0 := by
    intro q U v W _ _ φ hq hv hΦ
    have hF := trunc_analytic hRM hδY hA h𝔔 (Isq hD RW ωY q) (enl q (RX + 9)) (hsX q)
      (sBonds (sq0 (ΩD := ΩD) q)) U v φ hv hΦ
    have hu := (hspec q (Quad.move U v) hq hΦ).1
    have hu' : IsUnit ((fun w => Fsh hD RW hG m KY ωY q (Quad.move U (v + φ w))) 0 +
        compRestr (sBonds (sq0 (ΩD := ΩD) q))) := by
      simp only [map_zero, add_zero]
      exact hu
    exact gamOf_analyticAt (sBonds (sq0 (ΩD := ΩD) q)) hF hu'
  -- covariance
  have hcov : ∀ q Φ (u : Site (SequenceAverages.N0 S) → GLN), (toDomainsDirichlet S hM hR hD).InD q →
      (∀ x, u x ∈ G.complexified) → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
      Admissible hD RW 𝔔 (enl q (RX + 9)) (Φ.gauge u) → ∀ f,
        Γsh hD RW hG m KY ωY q (Φ.gauge u) ((dataKind S).act u f) =
          (dataKind S).act u (Γsh hD RW hG m KY ωY q Φ f) := by
    intro q Φ u hq hu hΦ hΦu f
    set T := sBonds (sq0 (ΩD := ΩD) q) with hT
    set w : Site (SequenceAverages.N0 S) → GLN := fun x => (u x)⁻¹ with hw
    have hFc : ∀ g, Fsh hD RW hG m KY ωY q (Φ.gauge u) ((dataKind S).act u g) =
        (dataKind S).act u (Fsh hD RW hG m KY ωY q Φ g) := fun g =>
      trunc_cov hRM hδY hA (Isq hD RW ωY q) (enl q (RX + 9)) (hsX q) T Φ u hu hΦ hΦu g
    obtain ⟨-, a1, a2, a3, a4, -⟩ := hspec q Φ hq hΦ
    set F₀ := Fsh hD RW hG m KY ωY q Φ with hF₀
    set Γ₀ := Γsh hD RW hG m KY ωY q Φ with hΓ₀
    set F₁ := Fsh hD RW hG m KY ωY q (Φ.gauge u) with hF₁
    have hF₁ : ∀ g, F₁ g = (dataKind S).act u (F₀ ((dataKind S).act w g)) := fun g => by
      rw [← hFc, act_act_inv]
    have hF₁l : (restrBonds T).comp F₁ = F₁ := by
      ext1 g
      simp only [ContinuousLinearMap.comp_apply]
      rw [hF₁, restr_act, ← ContinuousLinearMap.comp_apply (restrBonds T) F₀,
        show (restrBonds T).comp F₀ = F₀ by
          rw [hF₀]; unfold Fsh; rw [← ContinuousLinearMap.comp_assoc, restr_idem]]
    have hF₁r : F₁.comp (restrBonds T) = F₁ := by
      ext1 g
      simp only [ContinuousLinearMap.comp_apply]
      rw [hF₁, hF₁, ← restr_act, ← ContinuousLinearMap.comp_apply F₀ (restrBonds T),
        show F₀.comp (restrBonds T) = F₀ by
          rw [hF₀]; unfold Fsh
          rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, restr_idem]]
    let Γ' : Dat := (actL u).comp (Γ₀.comp (actL w))
    have b1 : F₁.comp Γ' = restrBonds T := by
      ext1 g
      simp only [Γ', ContinuousLinearMap.comp_apply, actL_apply]
      rw [hF₁, act_inv_act, ← ContinuousLinearMap.comp_apply F₀ Γ₀, a1, restr_act, act_act_inv]
    have b2 : Γ'.comp F₁ = restrBonds T := by
      ext1 g
      simp only [Γ', ContinuousLinearMap.comp_apply, actL_apply]
      rw [hF₁, act_inv_act, ← ContinuousLinearMap.comp_apply Γ₀ F₀, a2, restr_act, act_act_inv]
    have b3 : Γ'.comp (restrBonds T) = Γ' := by
      ext1 g
      simp only [Γ', ContinuousLinearMap.comp_apply, actL_apply]
      rw [← restr_act, ← ContinuousLinearMap.comp_apply Γ₀ (restrBonds T), a3]
    have b4 : (restrBonds T).comp Γ' = Γ' := by
      ext1 g
      simp only [Γ', ContinuousLinearMap.comp_apply, actL_apply]
      rw [restr_act, ← ContinuousLinearMap.comp_apply (restrBonds T) Γ₀, a4]
    have hΓ₁ : Γsh hD RW hG m KY ωY q (Φ.gauge u) = Γ' := (gamOf_eq T F₁ Γ' hF₁l hF₁r b1 b2 b3 b4).2
    rw [hΓ₁]
    simp only [Γ', ContinuousLinearMap.comp_apply, actL_apply]
    rw [act_inv_act]
  have hTR : ∀ q : Cube S hM hR, sBonds (sq0 (ΩD := ΩD) q) ⊆ retainedLayerBonds S ΩD :=
    fun q c hc => (mem_sBonds_sq0 hc).1
  have hT0 : ∀ (q : Cube S hM hR) c, c ∈ sBonds (sq0 (ΩD := ΩD) q) → cm c ∈ enl q 0 :=
    fun q c hc => (mem_sBonds_sq0 hc).2
  have hΓr := fun q Φ hq hΦ => (hspec q Φ hq hΦ).2.2.2.1
  have hΓl := fun q Φ hq hΦ => (hspec q Φ hq hΦ).2.2.2.2.1
  have hent := fun q Φ hq hΦ c c' Z hc hc' => (hspec q Φ hq hΦ).2.2.2.2.2 c c' Z hc hc'
  refine ⟨gam_family G 𝔔 hRM (fun q => sBonds (sq0 (ΩD := ΩD) q)) hTR hT0 (Γsh hD RW hG m KY ωY) hCent hθ
    hΓr hΓl hent hloc hholo hcov hbar hbar hbar1 hbar1 ω₁ hω₁, ?_⟩
  have h := gam_family G 𝔔 hRM (fun q => sBonds (sq0 (ΩD := ΩD) q)) hTR hT0 (Γsh hD RW hG m KY ωY) hCent hθ
    hΓr hΓl hent hloc hholo hcov (fun _ _ => (1 : ℝ)) hbar hone hbar1 ω₁ hω₁
  have e : (fun (q : DCube hD) (Φ : Quad S N) => (hMul (fun _ => (1 : ℝ))).comp
      ((Γsh hD RW hG m KY ωY q.1 Φ).comp (hMul (hbar q.1)))) =
      fun q Φ => (Γsh hD RW hG m KY ωY q.1 Φ).comp (hMul (hbar q.1)) := by
    funext q Φ
    rw [hMul_one, ContinuousLinearMap.id_comp]
  rw [e] at h
  exact h

end WalkFamilies
end CoreLean

end

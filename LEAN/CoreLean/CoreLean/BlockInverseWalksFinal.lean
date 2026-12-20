import CoreLean.BlockInverseIV

/-! # `lem:block-inverse-walks` (core l. 10322), repaired

The statement of the core, with the repairs of SECTION10_PLAN.md (7 Dec 2026, defects (a)–(m)), in particular:
the block form `Y = QGQ^*` lives on the `𝔤^c`-valued data, and the operator inverted by the parametrix is the shifted
`Y + Σ_□𝒵_□ = Y + γ_ba_c²(1 − π)` on all the matrix-valued data (`𝒵_□ = γ_bh̄_□a_c²(1 − π)h̄_□`, `a_c` the spacing of the
bond); the Dirichlet domain is the torus (defect (m), FINDINGS.md); the family `(𝒴_ι)` is a family on `𝔔_u` (that of
`lem:block-walks` applied with `𝔔_u`) and an expansion of `Y` at the pairs as in `thm:walks` admissible for `𝔔_u`; the
constants: `θ_Γ` the rate of `lem:local-inverse`(ii) with `κ_b = max{κ, 1} + γ_b` and the row sums `4c₁` of the retained
bonds, `C_Γ = 8C_ent`, `C_ent = 2√NL³/γ_b` (the spacing factor `a_c^{-3}a_{c'} ≤ L³a_{j(c₋)}^{-2}` on `𝐁_□`), the factor
`L⁷` in the smallness condition (defect (l)), `A = C_Y + (1 + √N)γ_bL²` and `C_h = C_{pu}L²` in `θ_Θ`.

(i) For `□ ∈ 𝒟` and every pair on `□̃^{R_X+9}` admissible for `𝔔_Y`, `F_□ = 1_□(Σ_{ι ∈ I_□}𝒜_ι)1_□` (`Fsh`, the terms
`𝒜 = 𝒴 ⊕ 𝒵` with walks in `□̃^{32L}`) is invertible on the functions on `S_□ = {c | c₋ ∈ □̃⁰}` with the inverse `Γ_□`
(`Γsh`), whose entries are at most `√Na_c^{-3}a_{c'}(2/γ_b)e^{-θ_Γd(c₋, c'₋)}`; (ii) `h̄_□Γ_□h̄_□` and `Γ_□h̄_□` with the
walks `((□, R_X))` form families on `𝔔_Y` with `(C_Γ, -2, θ_Γ)`; (iv) if `c₁(½, θ_Γ/4)N''θ_Θ ≤ ½`, there is a family on
`𝔔_Y` with `(C_Γ(1 + c₁(¼, θ_Γ/4)), -2, θ_Γ/8)` which at every pair on `T^{(0)}` admissible for `𝔔_Y` and as in
`thm:walks` is an expansion of the inverse of `Y + Σ_□𝒵_□`. The hypotheses (iii) of `lem:parametrix-walks` are checked in
the proof (`block_inverse_iv`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
  RetainedUnit
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Classical in
/-- **`lem:block-inverse-walks`**, repaired (see the module documentation). -/
def BlockInverseWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ ccube : ℝ, 0 < ccube → ∀ aw : ℝ, 0 < aw →
  ∃ (m₀ e₀ mw : ℕ) (Mst cE γb δ₀ θΓ Cent : ℝ), 0 < cE ∧ 0 < γb ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 < θΓ ∧
    θΓ ≤ δ₀ / 16 / 2 ∧ 0 < Cent ∧
  ∀ S : SeqDom, ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    WalkSetting R₀ m₀ e₀ mw Mst S e m' →
  ∀ (RX RW : ℕ), 32 * S.L ≤ RX → ∀ (hRXW : RX ≤ RW), 27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
  let 𝔔u := Qu (hM := hM) (hR := hR) G ccube
  let 𝔔 := QY (hM := hM) (hR := hR) G ccube cE RX
  let D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  let δY := δ₀ / 16
  let Mw : ℝ := (S.L : ℝ) ^ S.mM
  ∀ (CY : ℝ) {I : Type} (ωY : I → RWalk hD RW) (bY : I → ℝ)
    (KY : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)), 0 ≤ CY →
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔u CY 2 δY ωY bY KY →
    (∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 = 0) → (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ') →
    (∀ Φ : Quad S N, Admissible hD RW 𝔔u Set.univ Φ → WalkConfig G S Set.univ aw Φ.U →
      IsWalkExpansion KY Φ (yop S hG D Φ.U)) →
    4 * (S.toContSeq).c1 (1 / 2) (δY / 2) * (Real.sqrt N * ((S.L : ℝ) ^ 7 * (countND RW * CY *
      Real.exp (-(11 * δY * Mw))))) ≤ γb / 8 →
  -- `𝔔_Y` is a family of local domains
  IsLocalDomains G 𝔔 ∧
  -- (i)
  (∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
    let T := sBonds (sq0 (ΩD := Set.univ) q)
    IsUnit (Fsh hD RW hG γb KY ωY q Φ + compRestr T) ∧
    (Fsh hD RW hG γb KY ωY q Φ).comp (Γsh hD RW hG γb KY ωY q Φ) = restrBonds T ∧
    (Γsh hD RW hG γb KY ωY q Φ).comp (Fsh hD RW hG γb KY ωY q Φ) = restrBonds T ∧
    (Γsh hD RW hG γb KY ωY q Φ).comp (restrBonds T) = Γsh hD RW hG γb KY ωY q Φ ∧
    (restrBonds T).comp (Γsh hD RW hG γb KY ωY q Φ) = Γsh hD RW hG γb KY ωY q Φ ∧
    ∀ (c c' : LBond S), c ∈ T → c' ∈ T → ∀ Z : Mat, ‖entry (Γsh hD RW hG γb KY ωY q Φ) c c' Z‖ ≤
      Real.sqrt N * ((c.ac ^ 3)⁻¹ * c'.ac) *
        (2 / γb * Real.exp (-(θΓ * dB S (layerInitialCenter c) (layerInitialCenter c')))) * ‖Z‖) ∧
  -- (ii)
  (∀ ω₁ : DCube hD → RWalk hD RW, (∀ q, (ω₁ q).cubes = [(q.1, RX)]) →
    let hbar := fun (q : Cube S hM hR) (c : LBond S) => hWDir S hM hR hD q (cm c)
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent) (-2) θΓ ω₁ (fun _ => 8 * Cent)
        (fun q Φ => (hMul (hbar q.1)).comp ((Γsh hD RW hG γb KY ωY q.1 Φ).comp (hMul (hbar q.1)))) ∧
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent) (-2) θΓ ω₁ (fun _ => 8 * Cent)
        (fun q Φ => (Γsh hD RW hG γb KY ωY q.1 Φ).comp (hMul (hbar q.1)))) ∧
  -- (iv)
  ((S.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 S.L RW *
      (8 * (S.toContSeq).c1 (1 / 4) θΓ * (S.L : ℝ) ^ (2 : ℤ).natAbs * countN2 S.L RW * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2) * (Cpu S.L * (S.L : ℝ) ^ 2) * S.L *
        ((δY * Mw)⁻¹ + Real.exp (-(11 * δY * Mw)))) ≤ 1 / 2 →
    ∃ b : biIdx hD hRXW ωY → ℝ,
      (∀ j, ∀ c ∈ ((biPW hD hRXW ωY) j).cubes, c.2 = 0 ∨ c.2 = RX) ∧ (∀ j (Φ Φ' : Quad S N), Φ.U = Φ'.U → (biPK hG hD hRXW γb KY ωY) j Φ = (biPK hG hD hRXW γb KY ωY) j Φ') ∧
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent * (1 + (S.toContSeq).c1 (1 / 4) (θΓ / 4))) (-2)
        (θΓ / 8) (biPW hD hRXW ωY) b (biPK hG hD hRXW γb KY ωY) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → WalkConfig G S Set.univ aw Φ.U →
        ∃ Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat),
          (yop S hG D Φ.U + zsum hG γb hD).comp Inv = ContinuousLinearMap.id ℂ _ ∧
          Inv.comp (yop S hG D Φ.U + zsum hG γb hD) = ContinuousLinearMap.id ℂ _ ∧ IsWalkExpansion (biPK hG hD hRXW γb KY ωY) Φ Inv)

/-- `c₁` and `r₁` depend on the sequence through `L` only. -/
lemma c1_congr {S R₀ : SeqDom} (h : S.L = R₀.L) (α δ : ℝ) :
    (S.toContSeq).c1 α δ = (R₀.toContSeq).c1 α δ := by
  have hL : (S.toContSeq).L = (R₀.toContSeq).L := h
  unfold Summation.ContSeq.c1
  rw [hL]

lemma r1_congr {S R₀ : SeqDom} (h : S.L = R₀.L) (α δ : ℝ) :
    (S.toContSeq).r1 α δ = (R₀.toContSeq).r1 α δ := by
  have hL : (S.toContSeq).L = (R₀.toContSeq).L := h
  unfold Summation.ContSeq.r1
  rw [hL]

/-- `r₁` decreases in the rate. -/
lemma r1_anti (R₀ : SeqDom) {α δ δ' : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hδδ : δ ≤ δ') :
    (R₀.toContSeq).r1 α δ' ≤ (R₀.toContSeq).r1 α δ := by
  unfold Summation.ContSeq.r1
  have hL : (1 : ℝ) ≤ (R₀.toContSeq).L := by
    have := (R₀.toContSeq).three_le_L
    exact_mod_cast (show 1 ≤ (R₀.toContSeq).L by omega)
  have hc : 0 ≤ 16 * Real.log (R₀.toContSeq).L + 4 := by
    have := Real.log_nonneg hL
    linarith
  refine max_le_max le_rfl ?_
  exact div_le_div_of_nonneg_left hc (mul_pos hα hδ) (mul_le_mul_of_nonneg_left hδδ hα.le)

/-- **`lem:block-inverse-walks`**, repaired: `BlockInverseWalksStatementT`. -/
theorem block_inverse_walks_T {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) : BlockInverseWalksStatementT G hG := by
  intro R₀ hL28 β hβ hβ1 ccube hccube aw haw
  obtain ⟨m₀, e₀, mw, Mst₀, cE, CE, Cχ, P, a, θc, CQ, κ, γb, CT, CP, CR, hcE, -, -, -, -, hγb, hBE⟩ :=
    block_extension hG hGc hconn R₀ hL28 β hβ hβ1 ccube hccube aw haw
  have hrate : 0 < P.rate := div_pos P.δ_sf_pos (by positivity)
  set δ₀ : ℝ := min P.rate 1 with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hrate one_pos
  have hδ₀1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀r : δ₀ ≤ P.rate := min_le_left _ _
  have hκγ : 0 < max κ 1 + γb := by have := le_max_right κ 1; linarith
  have hc1pos : 0 < (R₀.toContSeq).c1 (1 / 2) (P.rate / 8 / 2) := c1_pos R₀ (by norm_num) (by positivity)
  set θΓ : ℝ := min (δ₀ / 16 / 2 / 2) (min (P.rate / 8 / 2)
      (γb * (P.rate / 8) / (6 * (max κ 1 + γb) * (4 * (R₀.toContSeq).c1 (1 / 2) (P.rate / 8 / 2))))) with hθΓ
  have hθΓ0 : 0 < θΓ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hθΓδ : θΓ ≤ δ₀ / 16 / 2 := (min_le_left _ _).trans (by linarith)
  have hLR0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  set Cent : ℝ := 2 * Real.sqrt N * (R₀.L : ℝ) ^ 3 / γb with hCent
  have hCent0 : 0 < Cent := by positivity
  set Mst : ℝ := max Mst₀ (max ((R₀.toContSeq).r1 (1 / 2) (P.rate / 8 / 2))
    (max ((R₀.toContSeq).r1 (1 / 2) (δ₀ / 16 / 2)) (max ((R₀.toContSeq).r1 (1 / 4) (θΓ / 2 ^ 3))
      (max ((R₀.toContSeq).r1 (1 / 2) (θΓ / 2 ^ 3)) (8 * 2 ^ 3 * Real.log R₀.L / θΓ))))) with hMst
  refine ⟨m₀, e₀, mw, Mst, cE, γb, δ₀, θΓ, Cent, hcE, hγb, hδ₀0, hδ₀1, hθΓ0, hθΓδ, hCent0, ?_⟩
  intro S hM hR e m' hme heM hWS RX RW hRX hRXW hsep hD 𝔔u 𝔔 D δY Mw CY I ωY bY KY hCY hY hrad hindep hexp
    hsmallE
  obtain ⟨hSL, h10, he2, hm0, he0, hmw, h21, hn, hRM21, hMstS⟩ := hWS
  have hWS₀ : WalkSetting R₀ m₀ e₀ mw Mst₀ S e m' :=
    ⟨hSL, h10, he2, hm0, he0, hmw, h21, hn, hRM21, (le_max_left _ _).trans hMstS⟩
  obtain ⟨⟨h𝔔loc, -⟩, hpairs, -⟩ := hBE S hM hR hme heM hWS₀ RX RW hRX hRXW hsep hD (Or.inl rfl)
  -- the sizes
  have hSLr : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hMw1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have hMwRM : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  have hMstRM : Mst ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := hMstS.trans hMwRM
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hR2 : 2 * S.L ≤ S.R := by omega
  have hL28' : 28 ≤ S.L := hSL ▸ hL28
  have hWide : WideDom S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) := fun _ _ _ _ => Set.mem_univ _
  have hδY : 0 < δY := by positivity
  have hδY1 : δY ≤ 1 := by show δ₀ / 16 ≤ 1; linarith
  have hr1 : S.toContSeq.r1 (1 / 2) (P.rate / 8 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [r1_congr hSL]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hMstRM
  have hr1' : S.toContSeq.r1 (1 / 2) (δY / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [r1_congr hSL]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMstRM
  -- (i) at every admissible pair
  have hspecS : ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
      IsUnit (Fsh hD RW hG γb KY ωY q Φ + compRestr (sBonds (sq0 (ΩD := Set.univ) q))) ∧
      (Fsh hD RW hG γb KY ωY q Φ).comp (Γsh hD RW hG γb KY ωY q Φ) = restrBonds (sBonds (sq0 (ΩD := Set.univ) q)) ∧
      (Γsh hD RW hG γb KY ωY q Φ).comp (Fsh hD RW hG γb KY ωY q Φ) = restrBonds (sBonds (sq0 (ΩD := Set.univ) q)) ∧
      (Γsh hD RW hG γb KY ωY q Φ).comp (restrBonds (sBonds (sq0 (ΩD := Set.univ) q))) =
        Γsh hD RW hG γb KY ωY q Φ ∧
      (restrBonds (sBonds (sq0 (ΩD := Set.univ) q))).comp (Γsh hD RW hG γb KY ωY q Φ) =
        Γsh hD RW hG γb KY ωY q Φ ∧
      ∀ (c c' : LBond S), c ∈ sBonds (sq0 (ΩD := Set.univ) q) → c' ∈ sBonds (sq0 (ΩD := Set.univ) q) →
        ∀ Z : Mat, ‖entry (Γsh hD RW hG γb KY ωY q Φ) c c' Z‖ ≤
          Real.sqrt N * ((c.ac ^ 3)⁻¹ * c'.ac) *
            (2 / γb * Real.exp (-(θΓ * dB S (layerInitialCenter c) (layerInitialCenter c')))) * ‖Z‖ := by
    intro q Φ hq hΦ
    obtain ⟨v, B, hv, -, hB, -, hadm₀, hWC, hm, chart⟩ := hpairs q hq Φ hΦ
    have hvc : ∀ x, v x ∈ G.complexified := fun x => AverageHolo.carrier_le_complexified G hGc hconn (hv x)
    have hΦu : Admissible hD RW 𝔔u (enl q (32 * S.L)) Φ :=
      (admissible_Qu_of_QY G hΦ).mono (enl_mono' q (by omega))
    have hspec := Γsh_spec hG hD hsep hRM2 hn hWide P hm (retained_base_cells hm) B chart hγb hrate ccube hCY hδY
      hY hrad hindep hadm₀ (hexp _ hadm₀ hWC) hq (θ₀ := δY / 2 / 2) (by positivity) le_rfl
      (by show δ₀ / 16 / 2 / 2 ≤ P.rate / 16; linarith) hr1 hr1' hsmallE Φ hΦu v hv hvc hB
    simp only [c1_congr hSL] at hspec
    exact hspec
  -- (i) in the form of `lem:parametrix-walks`
  have hspec' : ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
      IsUnit (Fsh hD RW hG γb KY ωY q Φ + compRestr (sBonds (sq0 (ΩD := Set.univ) q))) ∧
      (Fsh hD RW hG γb KY ωY q Φ).comp (Γsh hD RW hG γb KY ωY q Φ) = restrBonds (sBonds (sq0 (ΩD := Set.univ) q)) ∧
      (Γsh hD RW hG γb KY ωY q Φ).comp (Fsh hD RW hG γb KY ωY q Φ) = restrBonds (sBonds (sq0 (ΩD := Set.univ) q)) ∧
      (Γsh hD RW hG γb KY ωY q Φ).comp (restrBonds (sBonds (sq0 (ΩD := Set.univ) q))) =
        Γsh hD RW hG γb KY ωY q Φ ∧
      (restrBonds (sBonds (sq0 (ΩD := Set.univ) q))).comp (Γsh hD RW hG γb KY ωY q Φ) =
        Γsh hD RW hG γb KY ωY q Φ ∧
      ∀ c c' Z, c ∈ sBonds (sq0 (ΩD := Set.univ) q) → c' ∈ sBonds (sq0 (ΩD := Set.univ) q) →
        ‖entry (Γsh hD RW hG γb KY ωY q Φ) c c' Z‖ ≤
          Cent * vectorBlockSpacing S (cm c) ^ (-2 : ℤ) * Real.exp (-(θΓ * S.dF (cm c) (cm c'))) * ‖Z‖ := by
    intro q Φ hq hΦ
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hspecS q Φ hq hΦ
    refine ⟨u1, u2, u3, u4, u5, fun c c' Z hc hc' => ?_⟩
    have hsp := spacing_inv_le hD hq hR2 hRM2 (mem_sBonds_sq0_univ.mp hc) (mem_sBonds_sq0_univ.mp hc')
    have hd : dB S (layerInitialCenter c) (layerInitialCenter c') = S.dF (cm c) (cm c') := by
      rw [dB, layerInitialCenter_val S hRM, layerInitialCenter_val S hRM]
    have he := u6 c c' hc hc' Z
    rw [hd] at he
    have hz := zpow_pos (vectorBlockSpacing_pos S (cm c)) (-2 : ℤ)
    have hE0 : 0 ≤ 2 / γb * Real.exp (-(θΓ * S.dF (cm c) (cm c'))) * ‖Z‖ := by positivity
    calc ‖entry (Γsh hD RW hG γb KY ωY q Φ) c c' Z‖
        ≤ Real.sqrt N * ((c.ac ^ 3)⁻¹ * c'.ac) *
          (2 / γb * Real.exp (-(θΓ * S.dF (cm c) (cm c')))) * ‖Z‖ := he
      _ = Real.sqrt N * ((c.ac ^ 3)⁻¹ * c'.ac) * (2 / γb * Real.exp (-(θΓ * S.dF (cm c) (cm c'))) * ‖Z‖) := by
          ring
      _ ≤ Real.sqrt N * ((S.L : ℝ) ^ 3 * vectorBlockSpacing S (cm c) ^ (-2 : ℤ)) *
          (2 / γb * Real.exp (-(θΓ * S.dF (cm c) (cm c'))) * ‖Z‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp hsN.le) hE0
      _ = Cent * vectorBlockSpacing S (cm c) ^ (-2 : ℤ) * Real.exp (-(θΓ * S.dF (cm c) (cm c'))) * ‖Z‖ := by
          rw [hCent, hSLr]
          field_simp
  -- the union of the families on `𝔔_Y`
  have hYQ := hY.mono (QY_sub_Qu G ccube cE RX)
  have hZ := zop_family hG (RW := RW) (m := γb) hγb.le hD hRM hRM2 𝔔 (walkZ hD RW) walkZ_cubes hδY.le
  have hA := IsWalkFamily.sum hYQ hZ
  refine ⟨h𝔔loc, hspecS, fun ω₁ hω₁ => gam_inst hG hD hRX 𝔔 h𝔔loc γb hδY.le hA hCent0.le hθΓ0.le hspec' hRM ω₁ hω₁,
    fun hsmall => ?_⟩
  -- (iv)
  have hMc : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (θΓ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      (S.toContSeq).r1 (1 / 2) (θΓ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      4 * |((2 : ℤ) : ℝ)| * Real.log S.L ≤ θΓ / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    intro k hk
    have h2k : (2 : ℝ) ^ k ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
    have hθk : θΓ / 2 ^ 3 ≤ θΓ / 2 ^ k := div_le_div_of_nonneg_left hθΓ0.le (by positivity) h2k
    have hθ8 : 0 < θΓ / 2 ^ 3 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [r1_congr hSL]
      refine (r1_anti R₀ (by norm_num) hθ8 hθk).trans ?_
      exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))).trans hMstRM
    · rw [r1_congr hSL]
      refine (r1_anti R₀ (by norm_num) hθ8 hθk).trans ?_
      exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hMstRM
    · have hlog : 8 * 2 ^ 3 * Real.log R₀.L / θΓ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))).trans hMstRM
      have hlog0 : 0 ≤ Real.log R₀.L := Real.log_nonneg (by rw [← hSLr]; exact hL1)
      rw [hSLr]
      have habs : |((2 : ℤ) : ℝ)| = 2 := by norm_num
      rw [habs]
      have h1 : 8 * Real.log R₀.L ≤ θΓ / 2 ^ 3 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
        rw [div_le_iff₀ hθΓ0] at hlog
        have : θΓ / 2 ^ 3 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) = ((S.R * S.L ^ S.mM : ℕ) : ℝ) * θΓ / 8 := by ring
        rw [this]
        linarith
      have h2 : θΓ / 2 ^ 3 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ θΓ / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hθk (Nat.cast_nonneg _)
      linarith
  obtain ⟨b, hradK, hindK, hK, hInv⟩ := block_inverse_iv hG hD hL28' hsep hRX hRXW hRM2 𝔔 h𝔔loc hCY hδY
    hδY1 hγb hθΓ0 (by show θΓ ≤ δ₀ / 16 / 2; exact hθΓδ) hCent0 hYQ hrad hindep hspec' hMc hsmall
  refine ⟨b, hradK, hindK, hK, fun Φ hΦ hWC => ?_⟩
  exact hInv Φ hΦ _ (hexp Φ (admissible_Qu_of_QY G hΦ) hWC)

end WalkFamilies
end CoreLean

end

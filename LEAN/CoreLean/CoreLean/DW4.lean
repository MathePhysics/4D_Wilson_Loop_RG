module

public import CoreLean.DW3
public import CoreLean.MW2a
public import CoreLean.UnitCompress

@[expose] public section

/-! # `lem:divergence-walks` on a wide Dirichlet domain `Ω_D`, with the radii of the last cubes

`DivergenceWalksStatementT'` is `DivergenceWalksStatementT` with the clause that the last cube of every walk of the
family has the radius `0`: the last factor of every term is a unit `𝒰_□` or `𝒱_□` of `lem:local-units`(iii), with the
walk `(□)` of radius `0` (the proof of `lem:minimiser-walks`(iv), core l. 10425, reads the second entry on `□̃_m⁴`).
`dw_products'` and `divergence_walks_T'` are `dw_products` and `divergence_walks_T` with this clause (the same proofs).
* `dw_products'`, `DivergenceWalksStatementT'`, `divergence_walks_T'`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **The three families of `lem:divergence-walks` and their union.** -/
theorem dw_products' {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (β : ℝ)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 1 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    {BG BP BU : ℝ} {IG IP IU IV : Type}
    {ωG : IG → RWalk hD RW} {bG : IG → ℝ} {KG : IG → Quad S N → F1 →L[ℂ] F1}
    {ωP : IP → RWalk hD RW} {bP : IP → ℝ} {KP : IP → Quad S N → F1 →L[ℂ] F1}
    {ωU : IU → RWalk hD RW} {bU : IU → ℝ} {KU : IU → Quad S N → E3 →L[ℂ] F1}
    {ωV : IV → RWalk hD RW} {bV : IV → ℝ} {KV : IV → Quad S N → E3 →L[ℂ] F1}
    (hG : IsWalkFamily G sourceKind1 (fieldKind1 β) 𝔔 BG 1 δ ωG bG KG)
    (hP : IsWalkFamily G (fieldKind1 β) sourceKind1 𝔔 BP (-1) δ ωP bP KP)
    (hU : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 BU 1 δ ωU bU KU)
    (hV : IsWalkFamily G (divKind β) sourceKind1 𝔔 BU 0 δ ωV bV KV)
    (hUl : ∀ i, (ωU i).last.2 = 0) (hVl : ∀ i, (ωV i).last.2 = 0) (hGr : ∀ i, (ωG i).first.2 = 0)
    (hUr : ∀ i, (ωU i).first.2 = 0)
    (KU' : IU → Quad S N → F1 →L[ℂ] F1) (hKU : ∀ i Φ, KU i Φ = (KU' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U)))
    (KV' : IV → Quad S N → F1 →L[ℂ] F1) (hKV : ∀ i Φ, KV i Φ = (KV' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U)))
    (hGl : G.LieInput) (hKUa : (∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωU i).last.1 0 → x ∈ SequenceOperators.bondsOf Ω μ) → (KU' i Φ).comp (LinearMap.toContinuousLinearMap (SequenceOperators.piF1 hGl Ω)) = KU' i Φ))
    (hKVa : (∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl (ωV i).last.1 0 → x ∈ SequenceOperators.bondsOf Ω μ) → (KV' i Φ).comp (LinearMap.toContinuousLinearMap (SequenceOperators.piF1 hGl Ω)) = KV' i Φ))
    (hGL : LieValued G KG) (hUL : LieValued G KU)
    (hGV : (∀ ι Φ f μ x, x ∉ enl (ωG ι).first.1 0 → KG ι Φ f μ x = 0))
    (hUV : (∀ ι Φ f μ x, x ∉ enl (ωU ι).first.1 0 → KU ι Φ f μ x = 0)) :
    let c := fun k : ℕ => (S.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 S.L RW
    let CG := BU + (c 0 * BG * BU + c 1 * BG * (c 0 * (S.L : ℝ) * BP * BU))
    ∃ b : dwI ωG ωP ωU ωV → ℝ,
      (∃ K' : dwI ωG ωP ωU ωV → Quad S N → F1 →L[ℂ] F1, (∀ i Φ, (dwK (ωG := ωG) (ωP := ωP) (ωU := ωU) (ωV := ωV) KG KP KU KV) i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
        (∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl ((dwW ωG ωP ωU ωV) i).last.1 0 → x ∈ SequenceOperators.bondsOf Ω μ) → (K' i Φ).comp (LinearMap.toContinuousLinearMap (SequenceOperators.piF1 hGl Ω)) = K' i Φ)) ∧
      (∀ i, ((dwW ωG ωP ωU ωV) i).first.2 = 0) ∧ (∀ i, ((dwW ωG ωP ωU ωV) i).last.2 = 0) ∧ LieValued G (dwK (ωG := ωG) (ωP := ωP) (ωU := ωU) (ωV := ωV) KG KP KU KV) ∧
      (∀ i Φ f μ x, x ∉ enl ((dwW ωG ωP ωU ωV) i).first.1 0 → (dwK (ωG := ωG) (ωP := ωP) (ωU := ωU) (ωV := ωV) KG KP KU KV) i Φ f μ x = 0) ∧
      IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ / 4) (dwW ωG ωP ωU ωV) b (dwK (ωG := ωG) (ωP := ωP) (ωU := ωU) (ωV := ωV) KG KP KU KV) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → ∀ (Gop Pop : F1 →L[ℂ] F1) (Uop Vop : E3 →L[ℂ] F1),
        IsWalkExpansion KG Φ Gop → IsWalkExpansion KP Φ Pop → IsWalkExpansion KU Φ Uop →
        IsWalkExpansion KV Φ Vop →
        IsWalkExpansion (dwK (ωG := ωG) (ωP := ωP) (ωU := ωU) (ωV := ωV) KG KP KU KV) Φ (Uop + (Gop.comp Vop + Gop.comp (Pop.comp Uop))) := by
  intro c CG
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have sk1 := sourceKind1_isBlockNorm (N := N) (S := S)
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have r0 := hr 0 (by norm_num)
  have r1' := hr 1 (by norm_num)
  simp only [pow_zero, div_one, pow_one] at r0 r1'
  have hδ2 : 0 < δ / 2 := half_pos hδ
  -- `W_ω𝒱_□`
  have f1 := prod_family hsep hG hV dk sk1 hδ r0.1 (hp_le (by norm_num) r0.2)
  -- `𝒫_ι𝒰_□`
  have f2 := prod_family hsep hP hU dk fk1 hδ r0.1 (hp_le (by norm_num) r0.2)
  have f2' := f2.congr_params rfl (show (-1 : ℤ) + 1 = 0 by norm_num) rfl
  -- `W_ω𝒫_ι𝒰_□`
  have f3 := prod_family hsep (hG.mono_rate sk1.nonneg (half_le_self hδ.le)) f2' dk sk1 hδ2 r1'.1
    (hp_le (by norm_num) r1'.2)
  have e4 : δ / 2 / 2 = δ / 4 := by ring
  have f1' := (f1.mono_rate dk.nonneg (show δ / 4 ≤ δ / 2 by linarith)).congr_params rfl
    (show (1 : ℤ) + 0 = 1 by norm_num) rfl
  have f3' := f3.congr_params rfl (show (1 : ℤ) + 0 = 1 by norm_num) e4
  have hU' := hU.mono_rate dk.nonneg (show δ / 4 ≤ δ by linarith)
  refine ⟨_, ⟨Sum.elim KU' (Sum.elim (fun x Φ => (KG x.1.1 Φ).comp (KV' x.1.2 Φ))
    (fun x Φ => (KG x.1.1 Φ).comp ((KP x.1.2.1.1 Φ).comp (KU' x.1.2.1.2 Φ)))), ?_, fun i Φ Ω hΩ => by
      rcases i with i | x | x
      · exact hKUa i Φ Ω hΩ
      · have hl : (RWalk.compose x.2).last = (ωV x.1.2).last := RWalk.compose_last x.2
        show ((KG x.1.1 Φ).comp (KV' x.1.2 Φ)).comp _ = _
        rw [ContinuousLinearMap.comp_assoc, hKVa x.1.2 Φ Ω (by rw [← hl]; exact hΩ)]
        rfl
      · have hl : (RWalk.compose x.2).last = (ωU x.1.2.1.2).last := by
          rw [RWalk.compose_last]
          exact RWalk.compose_last x.1.2.2
        show ((KG x.1.1 Φ).comp ((KP x.1.2.1.1 Φ).comp (KU' x.1.2.1.2 Φ))).comp _ = _
        rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
          hKUa x.1.2.1.2 Φ Ω (by rw [← hl]; exact hΩ)]
        rfl⟩, ?_, ?_,
    fun i => by
      rcases i with i | x | x
      exacts [hUL i, fun Φ _ μ y => hGL x.1.1 Φ _ μ y, fun Φ _ μ y => hGL x.1.1 Φ _ μ y],
    fun i => by
      rcases i with i | x | x
      exacts [hUV i, fun Φ _ μ y hy => hGV x.1.1 Φ _ μ y (by rw [← RWalk.compose_first x.2]; exact hy),
        fun Φ _ μ y hy => hGV x.1.1 Φ _ μ y (by rw [← RWalk.compose_first x.2]; exact hy)],
    (hU'.sum (f1'.sum f3')).congr_params ?_ rfl rfl, ?_⟩
  · rintro (i | x | x) Φ
    · exact hKU i Φ
    · show (KG _ Φ).comp (KV _ Φ) = _
      rw [hKV]
      rfl
    · show (KG _ Φ).comp ((KP _ Φ).comp (KU _ Φ)) = _
      rw [hKU]
      rfl
  · rintro (i | x | x)
    · exact hUr i
    · show (RWalk.compose x.2).first.2 = 0
      rw [RWalk.compose_first]
      exact hGr _
    · show (RWalk.compose x.2).first.2 = 0
      rw [RWalk.compose_first]
      exact hGr _
  · rintro (i | x | x)
    · exact hUl i
    · show (RWalk.compose x.2).last.2 = 0
      rw [RWalk.compose_last]
      exact hVl _
    · show (RWalk.compose x.2).last.2 = 0
      rw [RWalk.compose_last]
      show (RWalk.compose x.1.2.2).last.2 = 0
      rw [RWalk.compose_last]
      exact hUl _
  · simp only [CG, c, pow_zero, div_one, pow_one, Int.natAbs_zero, Int.natAbs_one]
    ring
  · intro Φ hΦ Gop Pop Uop Vop hxG hxP hxU hxV
    have x1 := prod_expansion hsep hG hV dk sk1 fk1 hδ r0.1 (hp_le (by norm_num) r0.2) Φ Gop Vop hΦ hxG hxV
    have x2 := prod_expansion hsep hP hU dk fk1 sk1 hδ r0.1 (hp_le (by norm_num) r0.2) Φ Pop Uop hΦ hxP hxU
    have x3 := prod_expansion hsep (hG.mono_rate sk1.nonneg (half_le_self hδ.le)) f2' dk sk1 fk1 hδ2 r1'.1
      (hp_le (by norm_num) r1'.2) Φ Gop (Pop.comp Uop) hΦ hxG x2
    exact hxU.sum (x1.sum x3)

end WalkFamilies
end CoreLean

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse
open SequenceOperators ConcretePairing SFBounds

variable {N : ℕ} [NeZero N]

open Classical in
/-- **`lem:divergence-walks`** (core l. 10078) on a wide Dirichlet domain `Ω_D`. -/
def DivergenceWalksStatementT' (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
  ∃ (m₀ e₀ mw : ℕ) (au cu δ₀ : ℝ), 0 < au ∧ 0 < cu ∧ 0 < δ₀ ∧
  ∀ mM : ℕ, ∃ CG : ℝ,
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := Qu (hM := hM) (hR := hR) (N := N) G cu
  let D := S.ef ⁻¹' ΩD
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD au Φ.U
  let Gv := fun U : Config N (SequenceAverages.N0 S) =>
    SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D (PairConcrete.aC_ne S)
  ∃ b : dwTI hD RW hRW → ℝ,
    (∀ i, ((dwTW hD RW hRW) i).last.2 = 0) ∧
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ₀ / 2 ^ 10) (dwTW hD RW hRW) b
      (dwTK hme heM hD G hG RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (dwTK hme heM hD G hG RW hRW) Φ (LinearMap.toContinuousLinearMap (Gv Φ.U ∘ₗ fSource Φ.U))

open Classical in
/-- **`lem:divergence-walks`** (core l. 10078) on a wide Dirichlet domain `Ω_D`, with the radius `0` of the first and of the last cubes
of the walks (`prop:parameter-field`(i)). -/
def DivergenceWalksStatementT'' (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ β : ℝ, 0 < β → β < 1 → ∀ (RW : ℕ) (hRW : 2 ≤ RW),
  ∃ (m₀ e₀ mw : ℕ) (au cu δ₀ : ℝ), 0 < au ∧ 0 < cu ∧ 0 < δ₀ ∧
  ∀ mM : ℕ, ∃ CG : ℝ,
  ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
    10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
    (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
    21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    27 * ((20 + 2 * RW) * S.L) ≤ S.R →
  ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
  let 𝔔 := Qu (hM := hM) (hR := hR) (N := N) G cu
  let D := S.ef ⁻¹' ΩD
  let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD au Φ.U
  let Gv := fun U : Config N (SequenceAverages.N0 S) =>
    SFBounds.GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 D (PairConcrete.aC_ne S)
  ∃ b : dwTI hD RW hRW → ℝ,
    (∃ K' : dwTI hD RW hRW → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S),
      (∀ i Φ, (dwTK hme heM hD G hG RW hRW) i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
        (∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
          (∀ μ x, x ∈ enl ((dwTW hD RW hRW) i).last.1 0 → x ∈ bondsOf Ω μ) → (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)) ∧
    (∀ i, ((dwTW hD RW hRW) i).first.2 = 0) ∧ (∀ i, ((dwTW hD RW hRW) i).last.2 = 0) ∧ LieValued G (dwTK hme heM hD G hG RW hRW) ∧
    (∀ i Φ f μ x, x ∉ enl ((dwTW hD RW hRW) i).first.1 0 → (dwTK hme heM hD G hG RW hRW) i Φ f μ x = 0) ∧
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ₀ / 2 ^ 10) (dwTW hD RW hRW) b
      (dwTK hme heM hD G hG RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (dwTK hme heM hD G hG RW hRW) Φ (LinearMap.toContinuousLinearMap (Gv Φ.U ∘ₗ fSource Φ.U))

/-- **`lem:divergence-walks`** (core l. 10078) on a wide Dirichlet domain `Ω_D`. -/
theorem divergence_walks_T'' (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : DivergenceWalksStatementT'' G hG := by
  classical
  intro R₀ h28 β hβ0 hβ1 RW hRW
  have hh₀ : 1 ≤ hS R₀ := by unfold SequenceAverages.hS; omega
  have hL3 : 3 ≤ R₀.L := by omega
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (by omega : 1 < R₀.L)
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, -, -, hδsf, hWS⟩ :=
    walk_structure_T' G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₂, e₂, mw₂, au₂, cu₂, CP, δp, hau₂, hcu₂, hδp, hPW⟩ :=
    projection_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₃, e₃, mw₃, -, -, aw₃, haw₃, hVU⟩ := vector_unit_at_config R₀ G hGc hG hconn
  obtain ⟨m₄, -, c₄, hc₄, hunits⟩ := gw_cube_units G hGc hG hconn (hS R₀) hh₀ R₀.L hL3
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (δsf / 2 ^ 17) (δp / 2 ^ 8) := ⟨_, rfl⟩
  have hδ : 0 < δ := (lt_min (div_pos hδsf (by norm_num)) (div_pos hδp (by norm_num))).trans_eq hδdef.symm
  have hδG : δ ≤ δsf / 2 ^ 17 := hδdef.trans_le (min_le_left _ _)
  have hδP : δ ≤ δp / 2 ^ 8 := hδdef.trans_le (min_le_right _ _)
  obtain ⟨m₅, e₅, mw₅, Mst, ccube, cwL, Clf, hcc, -, -, hLU⟩ :=
    local_units hG hGc hconn R₀ h28 β hβ0 hβ1 (4 * δ) (mul_pos (by norm_num) hδ)
  -- the thresholds
  obtain ⟨nM, hnM⟩ := pow_unb_R Mst hL1
  choose nr hnr using fun k : Fin 2 => pow_unb_R ((R₀.toContSeq).r1 (1 / 4) (δ / 2 ^ (k : ℕ))) hL1
  choose nl hnl using fun k : Fin 2 => pow_unb_R (8 * Real.log R₀.L / (δ / 2 ^ (k : ℕ))) hL1
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅, e₁ + e₂ + e₃ + e₅, mw₁ + mw₂ + mw₃ + mw₅ + nM + ∑ k, nr k + ∑ k, nl k,
    min aw₁ (min au₂ aw₃), min cw₁ (min cu₂ (min ccube c₄)), 2 ^ 8 * δ,
    (by simp only [lt_min_iff]; exact ⟨haw₁, hau₂, haw₃⟩),
    (by simp only [lt_min_iff]; exact ⟨hcw₁, hcu₂, hcc, hc₄⟩), by positivity, ?_⟩
  intro mM
  obtain ⟨Cu, -, hLUS⟩ := hLU mM
  refine ⟨dwCG R₀ RW δ (2 * Bw) CP Cu, ?_⟩
  intro S hSL hmM hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep ΩD hD hWD 𝔔 D good Gv
  have hSh : hS S = hS R₀ := by unfold SequenceAverages.hS; rw [hSL]
  have hL1S : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hXRM : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hL1S])) hRM
  have hpow : ∀ n : ℕ, n ≤ S.mM → (R₀.L : ℝ) ^ n ≤ (S.L : ℝ) ^ S.mM := fun n hn => by
    rw [← hSL]; exact pow_le_pow_right₀ hL1S hn
  have hMst : Mst ≤ (S.L : ℝ) ^ S.mM := hnM.le.trans (hpow nM (by omega))
  have hsr : ∑ k, nr k ≤ S.mM := by omega
  have hsl : ∑ k, nl k ≤ S.mM := by omega
  have hr : ∀ k : ℕ, k ≤ 1 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      8 * Real.log S.L ≤ δ / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    intro k hk
    have hnrk : nr ⟨k, by omega⟩ ≤ S.mM :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (nr i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsr
    have hnlk : nl ⟨k, by omega⟩ ≤ S.mM :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le (nl i)) (Finset.mem_univ ⟨k, by omega⟩)).trans hsl
    refine ⟨?_, ?_⟩
    · rw [r1_congrL hSL]
      exact ((hnr ⟨k, by omega⟩).le.trans (hpow _ hnrk)).trans hXRM
    · have hpos : 0 < δ / 2 ^ k := div_pos hδ (by positivity)
      have h := ((hnl ⟨k, by omega⟩).le.trans (hpow _ hnlk)).trans hXRM
      rw [div_le_iff₀ hpos] at h
      rw [show Real.log S.L = Real.log R₀.L by rw [hSL], mul_comm (δ / 2 ^ k)]
      exact h
  have h120 : 120 ≤ S.L ^ S.mT := le_trans (Nat.mul_le_mul_left 10 hM) hT10.le
  have h16 : (16 : ℝ) ≤ ellT S.L S.mT := by
    have h : (120 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast h120
    show (16 : ℝ) ≤ 2 * (S.L : ℝ) ^ S.mT
    linarith only [h]
  -- the four families
  obtain ⟨-, -, -, bG, hGr, hGL, hGV, hGf, hGx⟩ :=
    hWS S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  obtain ⟨-, bP, hPf, hPx⟩ :=
    hPW S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hsep hD
  obtain ⟨-, -, hiii⟩ := hLUS S hmM hM hR hme heM
    ⟨hSL, hT10, he, by omega, by omega, by omega, hRe, hnn, hRM, hMst⟩ h16 RW hD Fact.out
  obtain ⟨⟨bU, hUf⟩, bV, hVf⟩ := hiii (walkZ hD RW) (fun _ => rfl)
  have hc1 : min cw₁ (min cu₂ (min ccube c₄)) ≤ cw₁ := min_le_left _ _
  have hc2 : min cw₁ (min cu₂ (min ccube c₄)) ≤ cu₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : min cw₁ (min cu₂ (min ccube c₄)) ≤ ccube :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : min cw₁ (min cu₂ (min ccube c₄)) ≤ c₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha1 : min aw₁ (min au₂ aw₃) ≤ aw₁ := min_le_left _ _
  have ha2 : min aw₁ (min au₂ aw₃) ≤ au₂ := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : min aw₁ (min au₂ aw₃) ≤ aw₃ := (min_le_right _ _).trans (min_le_right _ _)
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  have hGf' := (hGf.mono (Qw_mono G hc1)).mono_rate sourceKind1_isBlockNorm.nonneg
    ((hδG.trans (le_of_eq (by ring))) : δ ≤ δsf / 2 ^ 17)
  have hPf' := (hPf.mono (Qw_mono G hc2)).mono_rate (fieldKind1_isBlockNorm β).nonneg hδP
  have hUf' := (hUf.mono (Qw_mono G hc3)).congr_params rfl rfl (show 4 * δ / 4 = δ by ring)
  have hVf' := (hVf.mono (Qw_mono G hc3)).congr_params rfl rfl (show 4 * δ / 4 = δ by ring)
  obtain ⟨b, hfac, hfirst, hlast, hlie, hvan, hK, hKx⟩ := dw_products' (𝔔 := 𝔔) β hsep hδ hr hGf' hPf' hUf' hVf'
    (fun _ => rfl) (fun _ => rfl) hGr (fun _ => rfl)
    (fun q Φ => LinearMap.toContinuousLinearMap (HL (hWDir S hM hR hD q.1) ∘ₗ
      vectorCubeGreen hM hR hme heM hD hG Φ.U q.1 ∘ₗ HL (hWDir S hM hR hD q.1)))
    (fun q Φ => ContinuousLinearMap.ext fun _ => rfl)
    (fun q Φ => LinearMap.toContinuousLinearMap (restrictBondsL (S.ef ⁻¹' ΩD) ∘ₗ
      ((HL (hWDir S hM hR hD q.1) * WalkLocal.Asop S hG Φ.U - WalkLocal.Asop S hG Φ.U * HL (hWDir S hM hR hD q.1)) -
        HL (hWDir S hM hR hD q.1) * vectorCubeProjectionPart hM hR hme heM hD hG Φ.U q.1) ∘ₗ
      vectorCubeGreen hM hR hme heM hD hG Φ.U q.1 ∘ₗ HL (hWDir S hM hR hD q.1)))
    (fun q Φ => ContinuousLinearMap.ext fun _ => rfl) hG
    (fun q Φ Ω hΩ => ContinuousLinearMap.ext fun g => by
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
      exact unitG_comp_piF1 hG hme heM hD Φ.U q.1 hΩ g)
    (fun q Φ Ω hΩ => ContinuousLinearMap.ext fun g => by
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
      rw [green_HL_piF1 hG hme heM hD Φ.U q.1 hΩ g])
    hGL
    (fun q Φ _ μ x => HL_val_mem hG _ _ (vectorCubeGreen_val_mem hG hme heM hD Φ.U q.1 _) μ x) hGV
    (fun q Φ _ μ x hx => HL_apply_zero _ _ μ (hWDir_zero_of_not_mem0 hD (q := q.1) hx))
  refine ⟨b, hfac, hfirst, hlast, hlie, hvan, hK.congr_params ?_ rfl (by ring), fun Φ hΦ => ?_⟩
  · show dwCG S RW δ (2 * Bw) CP Cu = _
    exact dwCG_congr hSL RW δ (2 * Bw) CP Cu
  -- the expansions at a good quadruple
  have hadm1 := admissible_Qw_mono hc1 hΦ.1
  have hadm2 := admissible_Qw_mono hc2 hΦ.1
  have hGx' := hGx Φ ⟨hadm1, walkConfig_mono ha1 hΦ.2⟩
  have hPx' := hPx Φ ⟨hadm2, walkConfig_mono ha2 hΦ.2⟩
  have hUx : IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N) =>
      LinearMap.toContinuousLinearMap (unitU (hD := hD) hme heM hG q.1 Φ.U)) Φ
      (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
        LinearMap.toContinuousLinearMap (unitU (hD := hD) hme heM hG q.1 Φ.U)) := fun f => by
    rw [ContinuousLinearMap.sum_apply]
    exact hasSum_fintype (fun q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} => _)
  have hVx : IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N) =>
      LinearMap.toContinuousLinearMap (unitV (hD := hD) hme heM hG q.1 Φ.U)) Φ
      (∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
        LinearMap.toContinuousLinearMap (unitV (hD := hD) hme heM hG q.1 Φ.U)) := fun f => by
    rw [ContinuousLinearMap.sum_apply]
    exact hasSum_fintype (fun q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} => _)
  have hx := hKx Φ hΦ.1 _ _ _ _ hGx' hPx' hUx hVx
  -- the identity
  obtain ⟨hUc, hKG⟩ := hVU S hSL hM hR hme heM hT10 he (by omega) (by omega) (by omega) hRe hnn hRM hD Φ.U
    (walkConfig_mono ha3 hΦ.2)
  have hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := fun q hq => by
    dsimp only
    rw [cubeT_RL hme heM hD hq]
    show 2 * (S.L : ℝ) ≤ ((S.L ^ e : ℕ) : ℝ)
    have : 2 * S.L ≤ S.L ^ e :=
      calc 2 * S.L ≤ S.L * S.L := Nat.mul_le_mul_right _ (by omega)
        _ = S.L ^ 2 := by ring
        _ ≤ S.L ^ e := Nat.pow_le_pow_right S.Lpos he
    exact_mod_cast this
  have hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1S
    have h2 : 0 ≤ (S.L : ℝ) := by positivity
    nlinarith [hRM]
  have hKl : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q)) (vectorCubeOp hM hR hme heM hD hG Φ.U q)) :=
    fun q hq => (hunits S hSL hSh hnn hM hR hme heM he (by omega) hRe hD RW hc4 Φ hΦ.1 q hq).2.2
  intro s
  have hs := hx s
  have hid := divergence_identity hM hR hme heM hD hG Φ.U hUc (by omega) hRMS hnn hRMT hKl hKG s
  convert hs using 1
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
  rw [hid]
  abel

/-- **`lem:divergence-walks`** (core l. 10078) on a wide Dirichlet domain `Ω_D`, from `divergence_walks_T''`. -/
theorem divergence_walks_T' (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : DivergenceWalksStatementT' G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₀, e₀, mw, au, cu, δ₀, h1, h2, h3, h⟩ := divergence_walks_T'' G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  refine ⟨m₀, e₀, mw, au, cu, δ₀, h1, h2, h3, fun mM => ?_⟩
  obtain ⟨CG, hC⟩ := h mM
  refine ⟨CG, ?_⟩
  intro S hSL hmM hM hR e m' hme heM a1 a2 a3 a4 a5 a6 a7 a8 a9 ΩD hD hWD
  obtain ⟨b, -, -, hl, -, -, f, x⟩ := hC S hSL hmM hM hR hme heM a1 a2 a3 a4 a5 a6 a7 a8 a9 hD
  exact ⟨b, hl, f, x⟩

end WalkFamilies
end CoreLean

end

module

public import CoreLean.WS1
public import CoreLean.PW4
public import CoreLean.DW1
public import CoreLean.DW2b

@[expose] public section

/-! # `lem:divergence-walks` on a wide Dirichlet domain `Ω_D`

BALABAN_CORE.tex, l. 10078–10103. `DivergenceWalksStatementT` states `lem:divergence-walks` for the operator
`𝔰 ↦ Gf_𝔰` itself, in the setting of `ProjectionWalksStatementT` and `LocalUnitsStatement` with the torus as the
Dirichlet domain: there is a family of walk terms on `𝔔_u = Qu c_u`, from sources in divergence form to fields, with
the constants `(C_G, 1, 2^{-10}δ₀)`, which is an expansion of `𝔰 ↦ Gf_𝔰` (`G = GsD`, `f_𝔰 = fSource`) at every
admissible quadruple on `T^{(0)}` whose configuration is as in `thm:walks` (`WalkConfig`). As in the core (and in
`LocalUnitsStatement`, whose `C_u` carries the factor `e^{2LM_wδ₀}`), `C_G` depends on the block size `M_w = L^{m_M}`,
which the core fixes as a number depending on `L`, `G`, `β` (the later condition `θ_γ = c₁LN''C_GC_vxγ` is met by the
choice of `γ`, made after `M_w`); the statement quantifies `m_M` before `C_G`. The terms of the family are the
products of the proof (`dw_products`); the statement records the family and its constants, as
`ProjectionWalksStatementT` does.

The proof: the families of `G` (`walk_structure_T`, rate `2^{-17}δ_sf`), of `D_𝐔PD^*_𝐔` (`projection_walks_T`,
rate `2^{-8}δ_p`) and of the units `𝒰_□`, `𝒱_□` (`local_units`(iii) at the rate `4δ`, so that their rate is `δ`), at
the common rate `δ = min(2^{-17}δ_sf, 2^{-8}δ_p)` on `𝔔_u(c)`, `c` the least of the four numbers; `dw_products` gives
the union with the rate `δ/4 = 2^{-10}(2^8δ)`; at a good quadruple the four families are expansions of `G`,
`D_𝐔PD^*_𝐔`, `Σ_□𝒰_□`, `Σ_□𝒱_□` (finite sums), and `divergence_identity` (with the local units of `gw_cube_units`
and the global unit of `vector_unit_at_config`) identifies the sum with `𝔰 ↦ Gf_𝔰`.
* `dwTI`, `dwTW`, `dwTK`, `DivergenceWalksStatementT`, `dwCG`, `divergence_walks_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldDecay CompressedInverse
open SequenceOperators ConcretePairing SFBounds

variable {N : ℕ} [NeZero N]

/-- **The indices of the family of `lem:divergence-walks`** on a wide Dirichlet domain `Ω_D`. -/
abbrev dwTI {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW) : Type :=
  dwI (gwsW hD RW hRW) (pwDW (supWalk hD RW) (sbiWT hD RW hRW)) (walkZ hD RW) (walkZ hD RW)

/-- **The walks of the family of `lem:divergence-walks`** on a wide Dirichlet domain `Ω_D`: those of the union of `𝒰_□`, `W_ω𝒱_□` and
`W_ω𝒫_ι𝒰_□`, with the families of `G` (`gwsW`), of `D_𝐔PD^*_𝐔` (`pwDW`) and of the units (`walkZ`). -/
abbrev dwTW {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW) :
    dwTI hD RW hRW → RWalk hD RW :=
  dwW (gwsW hD RW hRW) (pwDW (supWalk hD RW) (sbiWT hD RW hRW)) (walkZ hD RW) (walkZ hD RW)

/-- **The terms of the family of `lem:divergence-walks`** on a wide Dirichlet domain `Ω_D`. -/
abbrev dwTK {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {e m' : ℕ} (hme : m' + 1 ≤ e)
    (heM : e + 1 ≤ S.mM) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (G : GaugeGroup N)
    (hG : G.LieInput) (RW : ℕ) (hRW : 2 ≤ RW) :=
  dwK (ωG := gwsW hD RW hRW) (ωP := pwDW (supWalk hD RW) (sbiWT hD RW hRW)) (ωU := walkZ hD RW) (ωV := walkZ hD RW)
    (gwsK hme heM hD G hG RW hRW)
    (pwDK hG (ωG := supWalk hD RW) (ωC := sbiWT hD RW hRW) (supKG hme heM hD) (sbiKT hG hme heM hD RW hRW))
    (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N) =>
      LinearMap.toContinuousLinearMap (unitU (hD := hD) hme heM hG q.1 Φ.U))
    (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N) =>
      LinearMap.toContinuousLinearMap (unitV (hD := hD) hme heM hG q.1 Φ.U))

open Classical in
/-- **`lem:divergence-walks`** (core l. 10078) on a wide Dirichlet domain `Ω_D`. -/
def DivergenceWalksStatementT (G : GaugeGroup N) (hG : G.LieInput) : Prop :=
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
    IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ₀ / 2 ^ 10) (dwTW hD RW hRW) b (dwTK hme heM hD G hG RW hRW) ∧
    ∀ Φ, good Φ → IsWalkExpansion (dwTK hme heM hD G hG RW hRW) Φ (LinearMap.toContinuousLinearMap (Gv Φ.U ∘ₗ fSource Φ.U))

/-- The constant `C_G` of `dw_products` with the families of `G`, `D_𝐔PD^*_𝐔` and the units. -/
def dwCG (T : SeqDom) (RW : ℕ) (δ BG BP BU : ℝ) : ℝ :=
  let c := fun k : ℕ => (T.toContSeq).c1 (1 / 4) (δ / 2 ^ k) * countN2 T.L RW
  BU + (c 0 * BG * BU + c 1 * BG * (c 0 * (T.L : ℝ) * BP * BU))

lemma dwCG_congr {S T : SeqDom} (h : S.L = T.L) (RW : ℕ) (δ BG BP BU : ℝ) :
    dwCG S RW δ BG BP BU = dwCG T RW δ BG BP BU := by
  unfold dwCG
  simp only [CoreLean.SFBounds.c1_congr h, h]

/-- **`lem:divergence-walks`** (core l. 10078) on a wide Dirichlet domain `Ω_D`. -/
theorem divergence_walks_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : DivergenceWalksStatementT G hG := by
  classical
  intro R₀ h28 β hβ0 hβ1 RW hRW
  have hh₀ : 1 ≤ hS R₀ := by unfold SequenceAverages.hS; omega
  have hL3 : 3 ≤ R₀.L := by omega
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (by omega : 1 < R₀.L)
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, -, -, hδsf, hWS⟩ :=
    walk_structure_T G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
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
  obtain ⟨-, -, -, bG, hGf, hGx⟩ :=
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
  obtain ⟨b, hK, hKx⟩ := dw_products (𝔔 := 𝔔) β hsep hδ hr hGf' hPf' hUf' hVf'
  refine ⟨b, hK.congr_params ?_ rfl (by ring), fun Φ hΦ => ?_⟩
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

end WalkFamilies
end CoreLean

end

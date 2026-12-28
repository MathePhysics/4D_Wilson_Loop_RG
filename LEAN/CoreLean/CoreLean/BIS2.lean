module

public import CoreLean.GD14
public import CoreLean.VW4d1
public import CoreLean.BII2

@[expose] public section

/-! # The family of `Y⁻¹` for walks of `Y` with the radii at most `2`

BALABAN_CORE.tex, `lem:block-inverse-walks`(iii), (iv) (l. 10341–10343), with the radii `0` and `2` of the walks of `Y`
and the factor `e^{-8δ_YM_w}` in place of `e^{-11δ_YM_w}` (FINDINGS, 9 Dec 2026): `block_inverse_iv_supp` with
`long_restr_entry_le2`. The walks of the terms have the radii at most `2` or `R_X`, and the first cube of each is
`(□, R_X)`, `□` the cube of its first factor `h̄_□Γ_□h̄_□`.
* `block_inverse_iv_supp2`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- **`lem:block-inverse-walks`(iii), (iv)** as `block_inverse_iv`, with the support of the outputs: the output of a term
vanishes at the bonds `c` with `c₋ ∉ □̃⁰`, `□` the first cube of its walk (the first factor is `h̄_□`), and a term reads
its argument at the bonds `c` with `c₋ ∈ □̃⁰`, `□` the last cube of its walk (the last factor is `Γ_□h̄_□`). -/
theorem block_inverse_iv_supp2 {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ}
    (hL28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRX : 32 * S.L ≤ RX) (hRXW : RX ≤ RW)
    (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (h𝔔 : IsLocalDomains G 𝔔)
    {CY δY γb θ Cent : ℝ} (hCY : 0 ≤ CY) (hδY : 0 < δY) (hδY1 : δY ≤ 1) (hγb : 0 < γb) (hθ : 0 < θ)
    (hθδ : θ ≤ δY / 2) (hCent : 0 < Cent) {I : Type} {ωY : I → RWalk hD RW} {bY : I → ℝ}
    {KY : I → Quad S N → Dat} (hY : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CY 2 δY ωY bY KY)
    (hrad : ∀ ι, ∀ c ∈ (ωY ι).cubes, c.2 ≤ 2) (hind : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → KY ι Φ = KY ι Φ')
    (hspec : ∀ q Φ, (toDomainsDirichlet S hM hR hD).InD q → Admissible hD RW 𝔔 (enl q (RX + 9)) Φ →
      IsUnit (Fsh hD RW hG γb KY ωY q Φ + compRestr (sBonds (sq0 (ΩD := ΩD) q))) ∧
      (Fsh hD RW hG γb KY ωY q Φ).comp (Γsh hD RW hG γb KY ωY q Φ) = restrBonds (sBonds (sq0 (ΩD := ΩD) q)) ∧
      (Γsh hD RW hG γb KY ωY q Φ).comp (Fsh hD RW hG γb KY ωY q Φ) = restrBonds (sBonds (sq0 (ΩD := ΩD) q)) ∧
      (Γsh hD RW hG γb KY ωY q Φ).comp (restrBonds (sBonds (sq0 (ΩD := ΩD) q))) =
        Γsh hD RW hG γb KY ωY q Φ ∧
      (restrBonds (sBonds (sq0 (ΩD := ΩD) q))).comp (Γsh hD RW hG γb KY ωY q Φ) =
        Γsh hD RW hG γb KY ωY q Φ ∧
      ∀ c c' Z, c ∈ sBonds (sq0 (ΩD := ΩD) q) → c' ∈ sBonds (sq0 (ΩD := ΩD) q) →
        ‖entry (Γsh hD RW hG γb KY ωY q Φ) c c' Z‖ ≤
          Cent * vectorBlockSpacing S (cm c) ^ (-2 : ℤ) * Real.exp (-(θ * S.dF (cm c) (cm c'))) * ‖Z‖)
    (hMc : ∀ k : ℕ, k ≤ 3 → (S.toContSeq).r1 (1 / 4) (θ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      (S.toContSeq).r1 (1 / 2) (θ / 2 ^ k) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      4 * |((2 : ℤ) : ℝ)| * Real.log S.L ≤ θ / 2 ^ k * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsmall : (S.toContSeq).c1 (1 / 2) (θ / 4) * countN2 S.L RW *
      (8 * (S.toContSeq).c1 (1 / 4) θ * (S.L : ℝ) ^ (2 : ℤ).natAbs * countN2 S.L RW * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2) * (Cpu S.L * (S.L : ℝ) ^ 2) * S.L *
        ((δY * (S.L : ℝ) ^ S.mM)⁻¹ + Real.exp (-(8 * δY * (S.L : ℝ) ^ S.mM)))) ≤ 1 / 2) :
    ∃ b : biIdx hD hRXW ωY → ℝ,
      (∀ j, ∀ c ∈ ((biPW hD hRXW ωY) j).cubes, c.2 ≤ 2 ∨ c.2 = RX) ∧ (∀ j (Φ Φ' : Quad S N), Φ.U = Φ'.U → (biPK hG hD hRXW γb KY ωY) j Φ = (biPK hG hD hRXW γb KY ωY) j Φ') ∧
      (∀ j Φ f (c : LBond S), cm c ∉ enl ((biPW hD hRXW ωY) j).first.1 0 → (biPK hG hD hRXW γb KY ωY) j Φ f c = 0) ∧
      (∀ j Φ (f f' : LBond S → Mat), (∀ c : LBond S, cm c ∈ enl ((biPW hD hRXW ωY) j).last.1 0 → f c = f' c) →
        (biPK hG hD hRXW γb KY ωY) j Φ f = (biPK hG hD hRXW γb KY ωY) j Φ f') ∧ (∀ j, ((biPW hD hRXW ωY) j).first.2 = RX) ∧
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (8 * Cent * (1 + (S.toContSeq).c1 (1 / 4) (θ / 4))) (-2)
        (θ / 8) (biPW hD hRXW ωY) b (biPK hG hD hRXW γb KY ωY) ∧
      ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ → ∀ Yop : Dat, IsWalkExpansion KY Φ Yop →
        ∃ Inv : Dat, IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (Yop + zsum hG γb hD) Inv ∧ IsWalkExpansion (biPK hG hD hRXW γb KY ωY) Φ Inv := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R := by exact_mod_cast hsep
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set CZ : ℝ := (1 + Real.sqrt N) * γb * (S.L : ℝ) ^ 2 with hCZ
  -- (a) the union of the two families
  have hZ := zop_family hG (RW := RW) (m := γb) hγb.le hD hRM hRM2 𝔔 (walkZ hD RW) walkZ_cubes hδY.le
  have hA : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (CY + CZ) 2 δY (Awalk hD RW ωY)
      (Sum.elim bY (fun _ => CZ)) (Aterm hD hG γb KY) := IsWalkFamily.sum hY hZ
  have hAent : ∀ ι Φ, Admissible hD RW 𝔔 (Awalk hD RW ωY ι).X Φ → ∀ c c' Z,
      ‖entry (Aterm hD hG γb KY ι Φ) c c' Z‖ ≤ Sum.elim bY (fun _ => CZ) ι * vectorBlockSpacing S (cm c) ^ (2 : ℤ) *
        Real.exp (-(δY * (Awalk hD RW ωY ι).dist (cm c) (cm c'))) * ‖Z‖ :=
    fun ι Φ hΦ c c' Z => entry_le_of_family hRM hA ι Φ hΦ c c' Z
  -- the sets `S_□` and the functions `h̄_□`
  let Ssq : Cube S hM hR → Set (LBond S) := biSsq hD
  let hbar : Cube S hM hR → LBond S → ℝ := biHbar hD
  have hSsq : ∀ sq, Ssq sq ⊆ BlockFormDirichlet.retainedLayerBonds S ΩD ∧ ∀ c ∈ Ssq sq, cm c ∈ enl sq (RX + 4) := fun sq => by
    have h : ∀ c ∈ Ssq sq, c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD ∧ cm c ∈ enl sq 0 := fun c hc => by
      simp only [Ssq, biSsq] at hc
      split_ifs at hc with hq
      · exact mem_sBonds_sq0 hc
      · exact absurd hc (Set.notMem_empty c)
    exact ⟨fun c hc => (h c hc).1, fun c hc => CoreLean.WalkFamilies.enl_mono sq (by omega) (h c hc).2⟩
  have hbar01 : ∀ sq c, 0 ≤ hbar sq c ∧ hbar sq c ≤ 1 ∧
      (c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD → c ∉ Ssq sq → hbar sq c = 0) := fun sq c => by
    have h := (toDomainsDirichlet S hM hR hD).pu_mem sq (WalkBridge.lift S (cm c))
    have h' : 0 ≤ hWDir S hM hR hD sq (cm c) ∧ hWDir S hM hR hD sq (cm c) ≤ 1 := h
    refine ⟨h'.1, h'.2, fun hcD hc => ?_⟩
    simp only [Ssq, biSsq] at hc
    split_ifs at hc with hq
    · exact hWDir_zero_of_not_mem0 hD (fun h0 => hc ⟨hcD, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
    · exact CoreLean.WalkFamilies.hWDir_eq_zero hD hq _
  have hsum : ∀ c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD, ∑ sq ∈ Finset.univ.filter
      (fun sq => (toDomainsDirichlet S hM hR hD).InD sq), hbar sq c ^ 2 = 1 := fun c hc => by
    rw [Finset.sum_filter_of_ne (fun sq _ h => by
      by_contra hq
      exact h (by simp only [hbar, biHbar, CoreLean.WalkFamilies.hWDir_eq_zero hD hq]; ring))]
    exact hWDir_sum S hM hR hD (cm_mem_of_retained hc)
  have hLip : ∀ sq c c', |hbar sq c - hbar sq c'| ≤
      (Cpu S.L * (S.L : ℝ) ^ 2) * S.L * S.dF (cm c) (cm c') / (S.L : ℝ) ^ S.mM :=
    fun sq c c' => hWDir_lip_all hD sq c c'
  have hCh : 1 ≤ Cpu S.L * (S.L : ℝ) ^ 2 := by
    have h3 := three_le_Cpu S.L
    have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.Lpos)
    nlinarith
  -- (b) the terms outside `I_□`
  have hEent : ∀ sq ι, ι ∉ Isq hD RW ωY sq → ∀ Φ, Admissible hD RW 𝔔 (Awalk hD RW ωY ι).X Φ → ∀ c c' Z,
      ‖entry ((restrBonds (Ssq sq)).comp ((Aterm hD hG γb KY ι Φ).comp (restrBonds (Ssq sq)))) c c' Z‖ ≤
        Real.exp (-(8 * δY * (S.L : ℝ) ^ S.mM)) * Sum.elim bY (fun _ => CZ) ι *
          vectorBlockSpacing S (cm c) ^ (2 : ℤ) *
          Real.exp (-(δY / 2 * (Awalk hD RW ωY ι).dist (cm c) (cm c'))) * ‖Z‖ := by
    intro sq ι hι Φ hΦ c c' Z
    have h0 : 0 ≤ Real.exp (-(8 * δY * (S.L : ℝ) ^ S.mM)) * Sum.elim bY (fun _ => CZ) ι *
        vectorBlockSpacing S (cm c) ^ (2 : ℤ) *
        Real.exp (-(δY / 2 * (Awalk hD RW ωY ι).dist (cm c) (cm c'))) * ‖Z‖ := by
      have := hA.b_nonneg ι
      have := zpow_pos (vectorBlockSpacing_pos S (cm c)) (2 : ℤ)
      positivity
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD sq
    · have hS : Ssq sq = sBonds (sq0 (ΩD := ΩD) sq) := if_pos hq
      have hT : ∀ c ∈ Ssq sq, cm c ∈ enl sq 0 := fun c hc => (mem_sBonds_sq0 (hS ▸ hc)).2
      rcases ι with i | q'
      · exact long_restr_entry_le2 hRM hsepR hδY.le hY hrad hq (Ssq sq) hT i hι Φ hΦ c c' Z
      · have hout : ¬ enl q'.1 9 ⊆ enl sq (32 * S.L) := by
          intro h
          apply hι
          show (walkZ hD RW q').X ⊆ enl sq (32 * S.L)
          rw [X_single (walkZ_cubes q')]
          exact h
        rw [show Aterm hD hG γb KY (Sum.inr q') Φ = zop hG γb hD q'.1 from rfl,
          zop_restr_entry hG γb hsepR hq q'.2 hout (Ssq sq) hT c c' Z, norm_zero]
        exact h0
    · have hS : Ssq sq = ∅ := if_neg hq
      rw [hS, restr_empty, ContinuousLinearMap.zero_comp]
      unfold entry
      rw [ContinuousLinearMap.zero_apply, Pi.zero_apply, norm_zero]
      exact h0
  -- (c) the inverses `Γ_□` and the families of (ii)
  let Γ' : Cube S hM hR → Quad S N → Dat := biGam hG hD RW γb KY ωY
  have hΓ : ∀ sq Φ, Admissible hD RW 𝔔 (enl sq (RX + 9)) Φ →
      let F := (restrBonds (Ssq sq)).comp (((0 : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) +
        ∑' ι : Isq hD RW ωY sq, Aterm hD hG γb KY ι.1 Φ).comp (restrBonds (Ssq sq)))
      F.comp (Γ' sq Φ) = restrBonds (Ssq sq) ∧ (Γ' sq Φ).comp F = restrBonds (Ssq sq) ∧
      Γ' sq Φ = (Γ' sq Φ).comp (restrBonds (Ssq sq)) := by
    intro sq Φ hΦ F
    have hF : F = (restrBonds (Ssq sq)).comp ((∑' ι : Isq hD RW ωY sq, Aterm hD hG γb KY ι.1 Φ).comp
        (restrBonds (Ssq sq))) := by
      have h0 : (0 : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) = 0 := by ext; simp
      simp only [F, h0, zero_add]
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD sq
    · have hS : Ssq sq = sBonds (sq0 (ΩD := ΩD) sq) := if_pos hq
      have hG' : Γ' sq Φ = Γsh hD RW hG γb KY ωY sq Φ := if_pos hq
      obtain ⟨-, a1, a2, a3, -, -⟩ := hspec sq Φ hq hΦ
      rw [hF, hS, hG']
      exact ⟨a1, a2, a3.symm⟩
    · have hS : Ssq sq = ∅ := if_neg hq
      have hG' : Γ' sq Φ = 0 := if_neg hq
      rw [hF, hS, hG', restr_empty]
      simp
  obtain ⟨fam1, fam2⟩ := gam_inst hG hD hRX 𝔔 h𝔔 γb hδY.le hA hCent.le hθ.le hspec hRM
    (fun q => walk1 hD RW q.1 q.2 RX hRXW) (fun q => rfl)
  have e1 : (fun (q : DCube hD) (Φ : Quad S N) =>
      (hMul (hbar q.1)).comp ((Γsh hD RW hG γb KY ωY q.1 Φ).comp (hMul (hbar q.1)))) =
      fun q Φ => (hMul (hbar q.1)).comp ((Γ' q.1 Φ).comp (hMul (hbar q.1))) := by
    funext q Φ
    simp only [Γ', biGam, if_pos q.2]
  have e2 : (fun (q : DCube hD) (Φ : Quad S N) => (Γsh hD RW hG γb KY ωY q.1 Φ).comp (hMul (hbar q.1))) =
      fun q Φ => (Γ' q.1 Φ).comp (hMul (hbar q.1)) := by
    funext q Φ
    simp only [Γ', biGam, if_pos q.2]
  rw [e1] at fam1
  rw [e2] at fam2
  -- `lem:parametrix-walks`
  have hP := parametrix_walks (hD := hD) (RW := RW) G hL28 hsep 𝔔 (BlockFormDirichlet.retainedLayerBonds S ΩD) 2 δY θ (CY + CZ) (8 * Cent)
    (Real.exp (-(8 * δY * (S.L : ℝ) ^ S.mM))) (Cpu S.L * (S.L : ℝ) ^ 2) RX 0 hδY hδY1 hθ hθδ
    (by positivity) (by positivity) (Real.exp_pos _).le hCh hRXW (Awalk hD RW ωY) (Sum.elim bY (fun _ => CZ))
    (Aterm hD hG γb KY) hA hAent Ssq (Isq hD RW ωY) hbar hSsq hbar01 hsum hLip hEent Γ' hΓ
    (fun q => walk1 hD RW q.1 q.2 RX hRXW) (fun q => rfl) ⟨_, fam1⟩ ⟨_, fam2⟩ hMc hsmall
  obtain ⟨ωΘ, hcΘ, hfΘ, hrest⟩ := hP
  obtain rfl : ωΘ = biErrW hD hRXW ωY :=
    funext fun k => RWalk.ext_cubes ((hcΘ k).trans (errW_cubes _ _ _ _ _ k).symm)
  dsimp only at hrest
  obtain ⟨ωP, hcP, ⟨bP, famP⟩, hiii⟩ := hrest
  obtain rfl : ωP = biPW hD hRXW ωY := funext fun w => RWalk.ext_cubes (hcP w)
  -- the radii: `0` for the cubes of `𝒴 ⊕ 𝒵`, `R_X` for those of `Γ_□`
  have hA0 : ∀ (a : I ⊕ DCube hD), ∀ c ∈ (Awalk hD RW ωY a).cubes, c.2 ≤ 2 := by
    rintro (i | q') c hc
    · exact hrad i c hc
    · have e : (Awalk hD RW ωY (Sum.inr q')).cubes = [(q'.1, 0)] := walkZ_cubes q'
      rw [e, List.mem_singleton] at hc
      rw [hc]
      exact Nat.zero_le _
  have hradP : ∀ w, ∀ c ∈ (biPW hD hRXW ωY w).cubes, c.2 ≤ 2 ∨ c.2 = RX := by
    intro w c hc
    rw [hcP w] at hc
    rcases List.mem_append.mp hc with hc | hc
    · right
      rw [List.mem_singleton.mp hc]
    · obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hl
      rw [hcΘ k] at hcl
      rcases List.mem_append.mp hcl with hcl | hcl
      · exact Or.inl (hA0 _ c hcl)
      · right
        rw [List.mem_singleton.mp hcl]
  -- the terms do not depend on the second entry: neither do `𝒜_ι` nor `Γ_□ = gamOf(F_□)`
  have hAind : ∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → Aterm hD hG γb KY ι Φ = Aterm hD hG γb KY ι Φ' := by
    rintro (i | q') Φ Φ' h
    · exact hind i Φ Φ' h
    · rfl
  have hΓind : ∀ sq (Φ Φ' : Quad S N), Φ.U = Φ'.U → Γ' sq Φ = Γ' sq Φ' := by
    intro sq Φ Φ' h
    have hA' : ∀ ι, Aterm hD hG γb KY ι Φ = Aterm hD hG γb KY ι Φ' := fun ι => hAind ι Φ Φ' h
    simp only [Γ', biGam, Γsh, Fsh, hA']
  refine ⟨bP, hradP, fun j Φ Φ' h => ?_, fun w Φ f c hc => ?_, fun w Φ f f' hff => ?_,
    fun w => ?_, famP, fun Φ hΦ Yop hYop => ?_⟩
  · have hA' : ∀ ι, Aterm hD hG γb KY ι Φ = Aterm hD hG γb KY ι Φ' := fun ι => hAind ι Φ Φ' h
    have hΓ'' : ∀ sq, biGam hG hD RW γb KY ωY sq Φ = biGam hG hD RW γb KY ωY sq Φ' := fun sq => hΓind sq Φ Φ' h
    simp only [biPK, hA', hΓ'']
  · have hfirst : (biPW hD hRXW ωY w).first.1 = w.1.1.1 := by
      unfold RWalk.first
      simp only [hcP w]
      rfl
    rw [hfirst] at hc
    have h0 : hbar w.1.1.1 c = 0 := hWDir_zero_of_not_mem0 hD hc
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ((hbar w.1.1.1 c : ℝ) : ℂ) • (_ : Matrix (Fin N) (Fin N) ℂ) = 0
    rw [h0, Complex.ofReal_zero, zero_smul]
  · -- the last factor `Γ_□h̄_□` reads its argument on `□`, the last cube of the walk
    have hO : ∀ (sq : Cube S hM hR) (g g' : LBond S → Mat), (∀ c : LBond S, cm c ∈ enl sq 0 → g c = g' c) →
        biHop hD sq g = biHop hD sq g' := by
      intro sq g g' hg
      funext c
      simp only [biHop, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply, LinearMap.smul_apply,
        LinearMap.proj_apply]
      by_cases hc : cm c ∈ enl sq 0
      · rw [hg c hc]
      · have h0 : biHbar hD sq c = 0 := hWDir_zero_of_not_mem0 hD hc
        rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    have hΘlast : ∀ k, (biErrW hD hRXW ωY k).last = (k.1.2.1.1, RX) := fun k => by
      unfold RWalk.last
      simp [hcΘ k]
    by_cases hnil : w.1.2 = []
    · have hlast : (biPW hD hRXW ωY w).last = (w.1.1.1, RX) := by
        unfold RWalk.last
        simp only [hcP w, hnil, List.map_nil, List.flatten_nil, List.append_nil]
        rfl
      rw [hlast] at hff
      simp only [hnil, List.foldr_nil, ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply]
      rw [hO w.1.1.1 f f' hff]
    · have hlast : (biPW hD hRXW ωY w).last = (biErrW hD hRXW ωY (w.1.2.getLast hnil)).last := by
        unfold RWalk.last
        simp only [hcP w]
        obtain ⟨k0, hk0⟩ := List.exists_mem_of_ne_nil _ hnil
        rw [List.getLast_append_of_ne_nil _ (List.ne_nil_of_mem (List.mem_flatten.mpr
          ⟨_, List.mem_map.mpr ⟨k0, hk0, rfl⟩, List.head_mem (biErrW hD hRXW ωY k0).ne⟩))]
        exact getLast_flatten_map (fun k => (biErrW hD hRXW ωY k).cubes) (fun k => (biErrW hD hRXW ωY k).ne) _ hnil _
      rw [hlast, hΘlast] at hff
      simp only [ContinuousLinearMap.comp_apply]
      congr 3
      refine foldr_apply_eq_of_last _ w.1.2 hnil ?_
      split_ifs <;> simp only [neg_apply, ContinuousLinearMap.comp_apply,
        sub_apply] <;> rw [hO _ f f' hff]
  · unfold RWalk.first
    simp only [hcP w]
    rfl
  have hexp := IsWalkExpansion.sum hYop (zop_expansion hG γb hD Φ)
  obtain ⟨Inv, i1, i2, i3, i4⟩ := hiii Φ (Yop + zsum hG γb hD) hΦ hexp
  have h0 : (0 : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) = 0 := by ext; simp
  simp only [h0, zero_add] at i1 i2
  exact ⟨Inv, ⟨i1, i2, i3⟩, i4⟩

end WalkFamilies
end CoreLean

end

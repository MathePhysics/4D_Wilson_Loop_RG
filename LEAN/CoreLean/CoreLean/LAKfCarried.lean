module

public import CoreLean.LAConsMapK12
public import CoreLean.LAPairRestrictPush
public import CoreLean.LAKDirectTransport
public import CoreLean.LAKActionTransport

@[expose] public section

/-! # The functions of the constituents of the first kind under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "the terms `𝐄^{(j)}` of the domains in `Y` correspond by the
hypothesis. So the constituents of the first two kinds and their functions correspond." For a constituent
`((j, X, z), □)` of `F12`, formed at the restriction `q|_X` of a pair `q` on `Z`, its image is formed at the restriction
to `τ(X)` of `τ_*q`, which is `τ_*(q|_X)` (`restrictPairTo_push`). With the hypothesis of the proposition on the old
families, `𝐄'^{(j)}(τ(X), τ_*·, τ(z)) = 𝐄^{(j)}(X, ·, z)`, the functions `𝖪_𝔠 = ∫₀¹D_{X,ζ_□}` at forms which correspond
on `X̂` agree (`KDirect_consMap`): the projections `P𝓗` correspond, the fine sites within `4` of those of `X` lie in `X̂`,
and `ζ_{gidxMap □} ∘ τ = ζ_□` there (`gidxMap_zeta`, the fine sites of `X` being deep and `□` being `∅` or deep,
`f12_good`), so that `KDirect_carried_S` applies. For a constituent `((j, z), □)` of the second kind, with the numbers
`β'_j = β_j`, the function at the configuration of `τ_*q` and the image constituent agrees with that at `q`
(`KAction_consMap`).
* `four_le_P`, `KDirect_consMap`, `KAction_consMap`, `consKfP_consMap`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

variable {G : WGrid} {N : ℕ} [NeZero N]

variable (hmM : G.S'.mM = G.S.mM)
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
  (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
  (hab : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hab' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
  (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
  (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
  (hsm : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * (11 * (G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
  (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
    3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)

/-- `L^{m_M+n} ⩾ 4`. -/
lemma four_le_P : 4 ≤ G.S.L ^ (G.S.mM + G.n) := by
  have h80 : 80 * G.S.L ^ (G.mw + 1) ≤ G.S.L ^ G.S.mM := G.hMw
  have hL1 : 1 ≤ G.S.L ^ (G.mw + 1) := Nat.one_le_pow _ _ G.S.Lpos
  have hLn : 1 ≤ G.S.L ^ G.n := Nat.one_le_pow _ _ G.S.Lpos
  have e : G.S.L ^ (G.S.mM + G.n) = G.S.L ^ G.S.mM * G.S.L ^ G.n := pow_add _ _ _
  rw [e]
  have h4 : 4 ≤ G.S.L ^ G.S.mM := by omega
  calc 4 = 4 * 1 := rfl
    _ ≤ G.S.L ^ G.S.mM * G.S.L ^ G.n := Nat.mul_le_mul h4 hLn

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **The functions of a constituent of the first kind and of its image agree** (see the module documentation). -/
theorem KDirect_consMap {GG : GaugeGroup N} (hG : GG.LieInput) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hR : YRegion G Y) (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)) (hXX : fineSet G.T X ⊆ G.X)
      (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X)) (p : PairOn (N := N) G.T X),
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZZ : fineSet G.T Z ⊆ G.X)
    (hZZ' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (q : PairOn (N := N) G.T Z)
    {j : ℕ} {X : Set (Tor (ellT G.T.L G.T.mT))} {z : Tor (ellT G.T.L G.T.mT)} {i : GIdx G.S G.n}
    (hk : (Sum.inl (OldTerm.triple j X z, i) : ConsIdx G.S G.n) ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y)
    (H : Form1 N (SequenceAverages.N0 G.T)) (H' : Form1 N (SequenceAverages.N0 G.T'))
    (hH : ∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = H μ y) :
    KDirect (S := G.S') (n := G.n) hG (E' j) (G.cellMap z) (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i)
        (restrictPairTo G.T' Z' (G.domMap j X) (pairPush hZZ hZZ' q)) (formProj hG H') =
      KDirect (S := G.S) (n := G.n) hG (E j) z i (restrictPairTo G.T Z X q) (formProj hG H) := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hP4 : (4 : ℤ) ≤ (P : ℤ) := by exact_mod_cast four_le_P (G := G)
  obtain ⟨⟨hk12, -⟩, hcc⟩ := Finset.mem_filter.1 hk |>.imp_left Finset.mem_filter.1
  obtain ⟨hτT, -⟩ := (mem_consK12 OD T _ i).1 hk12
  have hcc0 : hatCells G.S G.n G.mw G.hmw G.hC hab X ⊆ Y := hcc
  obtain ⟨-, -, hfine, hdeep⟩ := triple_facts hmM hvd hdN hdN' hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt ((hT _).1 hτT) hcc0
  obtain ⟨hi, -, -⟩ := f12_good hmM hvd hdN hdN' hab hab' hsm hsm' hR OD OD' hNt T hT hk
  have hXX : fineSet G.T X ⊆ G.X := fun x hx => by
    have := hdeep x hx 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  rw [restrictPairTo_push hZZ hZZ' hXX hfine q]
  refine KDirect_carried_S hXX hfine hG (E j) (E' j) z (G.cellMap z) (hE j X z hXX hfine) i _
    (restrictPairTo G.T Z X q) (formProj hG H) (formProj hG H') (fun μ y hy => ?_) (fun x hx w hw => ?_)
    (fun x hx w hw => ?_)
  · rw [formProj_apply, formProj_apply, hH y (hXX hy.1) μ]
  · exact hdeep x hx w fun ν => (hw ν).trans (by linarith only [hP4])
  · -- the site `x + w` is deep
    have hd : ∀ w' : Fin 4 → ℤ, (∀ ν, |w' ν| ≤ 11 * (P : ℤ)) → ofs (ofs x w) w' ∈ G.X := fun w' hw' => by
      rw [GridMaps.ofs_ofs]
      refine hdeep x hx _ fun ν => ?_
      rw [Pi.add_apply]
      have t := abs_add_le (w ν) (w' ν)
      linarith only [t, hw ν, hw' ν, hP4]
    exact gidxMap_zeta hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hd i hi


include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **The functions of a constituent of the second kind and of its image agree**: `𝖪_𝔠 = −β_j∫₀¹𝖣^a` reads the form
and the configuration on the bonds of `X'` (`KAction_formP_sites`), where the restricted forms are carried, the
configurations of `q` and `τ_*q` correspond (`pairConfig_push`), the weights `φ_jh^{(j)}_z` correspond (`hBase_map`, and
`φ_j = 1` where `h^{(j)}_z ≠ 0`, these sites lying in `Ω_{n+1}` and their images in `Ω'_{n+1}` by the margins), and the
functions `ζ` correspond (`gidxMap_zeta`); then `KAction_carried_S` applies. -/
theorem KAction_consMap {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y) (OD : OldTermData G.S G.n)
    (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt) (T : Finset (OldTerm G.S)) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
    {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZZ : fineSet G.T Z ⊆ G.X)
    (hZZ' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (q : PairOn (N := N) G.T Z)
    {j : ℕ} {z : Site (SequenceAverages.N0 G.T)} {i : GIdx G.S G.n}
    (hk : (Sum.inl (OldTerm.pair j z, i) : ConsIdx G.S G.n) ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y)
    (H : Form1 N (SequenceAverages.N0 G.T)) (H' : Form1 N (SequenceAverages.N0 G.T'))
    (hH : ∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = H μ y) :
    KAction (S := G.S') (n := G.n) (β' j) (OD'.φ j) j (G.τ.map z) (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i)
        (pairConfig G.T' (pairPush hZZ hZZ' q)) H' =
      KAction (S := G.S) (n := G.n) (β j) (OD.φ j) j z i (pairConfig G.T q) H := by
  set P : ℕ := G.S.L ^ (G.S.mM + G.n) with hPdef
  have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
  have hP4 : (4 : ℤ) ≤ (P : ℤ) := by exact_mod_cast four_le_P (G := G)
  have ha := CoreLean.SequenceAverages.a0_pos G.T
  have hPa : (0 : ℝ) ≤ (P : ℝ) * SequenceAverages.a0 G.T := by positivity
  obtain ⟨⟨hk12, -⟩, hcc⟩ := Finset.mem_filter.1 hk |>.imp_left Finset.mem_filter.1
  obtain ⟨hτT, -⟩ := (mem_consK12 OD T _ i).1 hk12
  have hcc0 : hatCells G.S G.n G.mw G.hmw G.hC hab (actCube G.S j z) ⊆ Y := hcc
  have hτ := (hT _).1 hτT
  have hjn : j ≤ G.n := hτ.2.1
  obtain ⟨-, -, hfine, hdeep⟩ := pair_facts hmM hvd hsm hsm' hab hab' hR.lat hR.deep hR.marg hR.marg'
    hR.half hR.half' OD OD' hNt hτ hcc0
  obtain ⟨hi, -, hzX0⟩ := f12_good hmM hvd hdN hdN' hab hab' hsm hsm' hR OD OD' hNt T hT hk
  have hzX : z ∈ G.X := hzX0 j z rfl
  have hfa : fineSet G.T (actCube G.S j z) = DirectAction.cubeX G.T.L j z := fineSet_actCube G.S j z
  have hfa' : fineSet G.T' (actCube G.S' j (G.τ.map z)) = DirectAction.cubeX G.T'.L j (G.τ.map z) :=
    fineSet_actCube G.S' j (G.τ.map z)
  have hX0 : ∀ {x : Site (SequenceAverages.N0 G.T)}, x ∈ fineSet G.T (actCube G.S j z) → x ∈ G.X := fun hx => by
    have := hdeep _ hx 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
    rwa [GridMaps.ofs_zero] at this
  -- the sites of `X'` and their images lie in `Ω_{n+1}`, `Ω'_{n+1}`
  have hΩ : ∀ y ∈ DirectAction.cubeX G.T.L j z, G.S.ef y ∈ G.S.Ω (G.n + 1) ∧
      G.S'.ef (G.τ.map y) ∈ G.S'.Ω (G.n + 1) := fun y hy => by
    obtain ⟨cY, hcY, -, hyc⟩ := site_cell_of_hat hab hcc0 (x := y) ⟨y, hy, rfl⟩
    have hs : piSide (S := G.T) G.S.mM G.n = (P : ℝ) * SequenceAverages.a0 G.T := by
      rw [WalkFamilies.piSide_eq]; rfl
    have h1 := mem_cell.1 hyc
    rw [hs] at h1
    have hstep : stepSide G.S G.n = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S G.n
    have hstep' : stepSide G.S' G.n = (P : ℝ) * SequenceAverages.a0 G.T := by rw [stepSide_corr hmM, hstep]
    have hYg : GoodCell (G := G) cY := by
      refine ⟨latPt_spec G.T (hR.lat cY hcY), ?_⟩
      have := hR.deep cY hcY 0 fun ν => by rw [Pi.zero_apply, abs_zero]; positivity
      rwa [GridMaps.ofs_zero] at this
    have hyX : y ∈ G.X := hX0 (by rw [hfa]; exact hy)
    constructor
    · by_contra hc
      have h := hR.marg cY hcY (G.T.ef y) (by rw [hstep]; linarith only [h1, hPa]) (G.T.ef y) hc
      rw [sub_self, norm_zero] at h
      linarith only [h, stepSide_pos G.S G.n]
    · by_contra hc
      have h2 : ‖G.T'.ef (G.τ.map y) - G.cellMap cY‖ ≤ 3 * stepSide G.S' G.n := by
        rw [norm_map_sub hyX hYg, hstep']; linarith only [h1, hPa]
      have h := hR.marg' cY hcY (G.T'.ef (G.τ.map y)) h2 (G.T'.ef (G.τ.map y)) hc
      rw [sub_self, norm_zero] at h
      linarith only [h, stepSide_pos G.S' G.n]
  -- reduce to the forms restricted to `X'`
  have eL := KAction_formP_sites (S := G.S') (n := G.n) (β' j) (OD'.φ j) j (G.τ.map z)
    (gidxMap hmM hvd hdN hdN' hMs hMs' hsm hsm' i) (pairConfig G.T' (pairPush hZZ hZZ' q))
    (C := actCube G.S' j (G.τ.map z)) (fun y hy => ⟨y, hy, rfl⟩) H'
  have eR := KAction_formP_sites (S := G.S) (n := G.n) (β j) (OD.φ j) j z i (pairConfig G.T q)
    (C := actCube G.S j z) (fun y hy => ⟨y, hy, rfl⟩) H
  refine eL.symm.trans (Eq.trans ?_ eR)
  rw [hβ j]
  refine KAction_carried_S (Z := actCube G.S j z) (β j) (fun x hx => hX0 hx) (fun x hx w hw => ?_) ?_
    (OD.φ j) (OD'.φ j) j z (G.τ.map z) i _ (fun x hx v hv => ?_) (fun x hx => ?_)
  · -- the configurations correspond
    have hxw : ofs x w ∈ G.X := hdeep x hx w fun ν => (hw ν).trans (by linarith only [hP4])
    exact ⟨hxw, fun μ => pairConfig_push hZZ hZZ' q hxw μ⟩
  · -- the restricted forms are carried
    refine ⟨fun y hy μ => ?_, fun μ y' hy' => ?_, fun μ y hy => ?_⟩
    · show (if G.T'.ef (G.τ.map y) ∈ actCube G.S' j (G.τ.map z) then H' (G.τ.σ μ) (G.τ.map y) else 0) =
        (if G.T.ef y ∈ actCube G.S j z then H μ y else 0)
      have hiff : G.T'.ef (G.τ.map y) ∈ actCube G.S' j (G.τ.map z) ↔ G.T.ef y ∈ actCube G.S j z := by
        have e1 : G.T'.ef (G.τ.map y) ∈ actCube G.S' j (G.τ.map z) ↔
            G.τ.map y ∈ fineSet G.T' (actCube G.S' j (G.τ.map z)) := Iff.rfl
        have e2 : G.T.ef y ∈ actCube G.S j z ↔ y ∈ fineSet G.T (actCube G.S j z) := Iff.rfl
        rw [e1, e2, hfa, hfa']
        have hLL : G.T'.L = G.T.L := G.hL
        constructor
        · intro h μ'
          have := h (G.τ.σ μ')
          rw [cd_map hy hzX μ', hLL] at this
          exact this
        · intro h ν'
          obtain ⟨μ', rfl⟩ := G.τ.σ.surjective ν'
          rw [cd_map hy hzX μ', hLL]
          exact h μ'
      by_cases hm : G.T.ef y ∈ actCube G.S j z
      · rw [if_pos (hiff.2 hm), if_pos hm, hH y hy μ]
      · rw [if_neg (fun h => hm (hiff.1 h)), if_neg hm]
    · have hm : G.T'.ef y' ∈ actCube G.S' j (G.τ.map z) := by
        by_contra hm
        exact hy' (by show (if G.T'.ef y' ∈ actCube G.S' j (G.τ.map z) then H' μ y' else 0) = 0; rw [if_neg hm])
      have : y' ∈ fineSet G.T' (actCube G.S' j (G.τ.map z)) := hm
      rw [← hfine] at this
      obtain ⟨y, hy, rfl⟩ := this
      exact ⟨y, hy, rfl⟩
    · exact if_neg hy
  · -- the weights correspond
    have hx' : x ∈ DirectAction.cubeX G.T.L j z := by rw [← hfa]; exact hx
    have hxv : ofs x v ∈ G.X := hdeep x hx v fun ν => (hv ν).trans (by linarith only [hP4])
    have hL : G.T.L = G.S.L := rfl
    rw [hBase_map j hzX hxv]
    by_cases h0 : hBase G.T.L j z (ofs x v) = 0
    · rw [h0, mul_zero, mul_zero]
    · have hin : ofs x v ∈ DirectAction.cubeX G.T.L j z := fun μ => by
        have := hBase_ne_zero G.T.Lpos h0 μ
        omega
      obtain ⟨h1, h2⟩ := hΩ _ hin
      rw [OD.φ_one j _ (G.S.Ω_anti (show j + 1 ≤ G.n + 1 by omega) h1),
        OD'.φ_one j _ (G.S'.Ω_anti (show j + 1 ≤ G.n + 1 by omega) h2)]
  · -- the functions `ζ` correspond
    have hd : ∀ w' : Fin 4 → ℤ, (∀ ν, |w' ν| ≤ 11 * (P : ℤ)) → ofs x w' ∈ G.X :=
      fun w' hw' => hdeep x hx w' fun ν => (hw' ν).trans (by linarith only [hP0])
    exact gidxMap_zeta hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hd i hi


include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s in
/-- **The functions of a constituent of `F12` at the restrictions of `q` and of its image at those of `τ_*q` agree at
forms which correspond on `X̂`** (the hypothesis `hK` of `consFQ_transport`; `KDirect_consMap`, `KAction_consMap`). -/
theorem consKfP_consMap {GG : GaugeGroup N} (hG : GG.LieInput) {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hR : YRegion G Y) (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S)) (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
    (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)) (hXX : fineSet G.T X ⊆ G.X)
      (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X)) (p : PairOn (N := N) G.T X),
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZZ : fineSet G.T Z ⊆ G.X)
    (hZZ' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (q : PairOn (N := N) G.T Z)
    {k : ConsIdx G.S G.n} (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hab OD T Y)
    (H : Form1 N (SequenceAverages.N0 G.T)) (H' : Form1 N (SequenceAverages.N0 G.T'))
    (hH : ∀ y ∈ G.X, ∀ μ, H' (G.τ.σ μ) (G.τ.map y) = H μ y) :
    consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.T' Z' X (pairPush hZZ hZZ' q))
        (pairConfig G.T' (pairPush hZZ hZZ' q)) hc' Θc' (consMap hmM hvd hdN hdN' hMs hMs' hsm hsm' k) H' =
      consKfP hG Q OD E β cZ (fun X => restrictPairTo G.T Z X q) (pairConfig G.T q) hc Θc k H := by
  rcases k with ⟨⟨j, X, z⟩ | ⟨j, z⟩, i⟩ | c
  · exact KDirect_consMap hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hG hR OD OD' hNt T hT E E' hE hZZ hZZ' q hk
      H H' hH
  · exact KAction_consMap hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hR OD OD' hNt T hT β β' hβ hZZ hZZ' q hk
      H H' hH
  · exact absurd (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1 (not_inr_mem_consK12 OD T c)

end WGrid
end GridMaps
end CoreLean

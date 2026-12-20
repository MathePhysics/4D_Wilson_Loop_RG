import CoreLean.GridU17
import CoreLean.UnitInverseIV6

/-! # The factors of the parametrix of `lem:unit-inverse-walks` under grid maps

The restriction to a set of bonds is carried when the sets correspond at the bonds with their first end in `X`
(`restrBonds_tr`); so are the shift terms `𝒵^U_□` of a cube with `CubeOK` (`zopU_transport`) and their family on the
one-cube walks (`famTransport_zopU`), and the family `𝒜 = (𝒦_ιπ) ⊕ (𝒵^U_□)` of the parametrix is carried when the
family `𝒦` is (`famTransport_termA`). At a cube with `CubeOK`, `□̃^{K_Γ} ⊆ X`, at quadruples related by the grid map
on `□̃^{K_Γ}`, admissible there, at which the series `Σ_{X(ω_ι) ⊆ □̃^{K_Γ}}𝒦_ι` converge in both settings, the local
operator `F''_□` is carried (`FAU_transport`); then so is the local inverse `Γ''_□ = gamU 𝔔 R_W S'_□ F''_□`
(`gamU_transport`) when the admissibility on `□̃^{R_W+9}` passes to the second setting.
* `WGrid.restrBonds_tr`, `WGrid.SsqU_eq`, `WGrid.hbar_transport`, `WGrid.zopU_transport`, `WGrid.famTransport_zopU`,
  `WGrid.famTransport_termA`, `WGrid.FAU_transport`, `WGrid.gamU_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid)

/-- **The restriction to a set of bonds under the transport of the data**, when the sets correspond at the bonds with
their first end in `X`. -/
lemma restrBonds_tr {A : Set (LBond G.T)} {A' : Set (LBond G.T')}
    (hA : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ A' ↔ c ∈ A) (f : LBond G.T → Mat) :
    restrBonds A' (G.transportD f) = G.transportD (restrBonds A f) := by
  funext c'
  rw [restr_apply]
  by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := h
    rw [G.transportD_map, G.transportD_map, restr_apply]
    by_cases hm : c ∈ A
    · rw [if_pos ((hA c hc).2 hm), if_pos hm]
    · rw [if_neg (fun h' => hm ((hA c hc).1 h')), if_neg hm]
  · rw [G.transportD_nmem _ h, G.transportD_nmem _ h, ite_self]

omit [NeZero N] in
/-- `S'_□` is the set `S_□` of the parametrix of the block inverse. -/
lemma SsqU_eq {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) (q : Cube S hM hR) :
    SsqU hD q = biSsq hD q := rfl

variable {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
  {q : Cube G.T G.hM G.hR}

/-- **The multiplication by `h̄_□` under the transport of the data**, at a cube with `CubeOK`. -/
lemma hbar_transport (hq : G.CubeOK U U' q) (f : LBond G.T → Mat) :
    hMul (fun c => hWDir G.T' G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' c)) (G.transportD f) =
      G.transportD (hMul (fun c => hWDir G.T G.hM G.hR G.hD q (initialFine G.T c)) f) :=
  G.biHop_transport hq f

variable {GG : GaugeGroup N} (hG : GG.LieInput)

/-- **The shift term `𝒵^U_□` under the transport of the data**, at a cube with `CubeOK`, when the sets `S`, `S'` of
the shift correspond at the bonds with their first end in `X`. -/
lemma zopU_transport {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hSbs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs)
    (hq : G.CubeOK U U' q) (f : LBond G.T → Mat) :
    zopU hG G.hD' Sbs' (G.cm q) (G.transportD f) = G.transportD (zopU hG G.hD Sbs q f) := by
  funext c'
  show ((hWDir _ G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' c') ^ 2 : ℝ) : ℂ) •
    shiftU hG Sbs' c' (G.transportD f c') = G.transportD (zopU hG G.hD Sbs q f) c'
  by_cases h : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := h
    rw [G.transportD_map, G.transportD_map]
    show ((hWDir _ G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' (G.lbMap c hc)) ^ 2 : ℝ) : ℂ) •
        shiftU hG Sbs' (G.lbMap c hc) (f c) =
      ((hWDir _ G.hM G.hR G.hD q (initialFine G.T c) ^ 2 : ℝ) : ℂ) • shiftU hG Sbs c (f c)
    have hh : hWDir _ G.hM' G.hR' G.hD' (G.cm q) (initialFine G.T' (G.lbMap c hc)) =
        hWDir _ G.hM G.hR G.hD q (initialFine G.T c) := by
      rw [G.initialFine_lbMap]
      by_cases h0 : hWDir _ G.hM G.hR G.hD q (initialFine G.T c) ≠ 0 ∨
          hWDir _ G.hM' G.hR' G.hD' (G.cm q) (G.τ.map (initialFine G.T c)) ≠ 0
      · rw [G.hmapH hq _ hc h0]
      · push Not at h0
        rw [h0.1, h0.2]
    have hs : shiftU hG Sbs' (G.lbMap c hc) (f c) = shiftU hG Sbs c (f c) := by
      unfold shiftU
      by_cases hm : c ∈ Sbs
      · rw [if_pos ((hSbs c hc).2 hm), if_pos hm]
      · rw [if_neg (fun h' => hm ((hSbs c hc).1 h')), if_neg hm]
    rw [hh, hs]
  · have h0 : shiftU hG Sbs' c' 0 = 0 := by
      unfold shiftU
      split_ifs
      · rw [piProj_zero, sub_zero]
      · rw [sub_zero]
    rw [G.transportD_nmem _ h, G.transportD_nmem _ h, h0, smul_zero]

/-- **`eq:walk-locality` for the shift terms `𝒵^U_□`** on the walks `(□)`. -/
theorem famTransport_zopU {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hSbs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (walkZ G.hD RW)
      (fun q (_ : Quad G.T N) => zopU hG G.hD Sbs q.1) (walkZ G.hD' RW)
      (fun q (_ : Quad G.T' N) => zopU hG G.hD' Sbs' q.1) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (Nat.zero_le _) _ _ fun q q' hq' Φ Φ' hok _ _ f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    exact G.zopU_transport hG hSbs hok f

variable {RW : ℕ} {I I' : Type} {ω : I → RWalk G.hD RW} {ω' : I' → RWalk G.hD' RW}
  {K : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
  {K' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
  {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}

/-- **`eq:walk-locality` for the family `𝒜 = (𝒦_ιπ) ⊕ (𝒵^U_□)` of the parametrix**, from that for `𝒦`. -/
theorem famTransport_termA {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hSbs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs)
    (hK : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K') :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim ω (walkZ G.hD RW)) (termA hG G.hD K Sbs) (Sum.elim ω' (walkZ G.hD' RW)) (termA hG G.hD' K' Sbs') := by
  have h1 := (hK.comp_right (T₁ := G.transportD) (projD hG G.T) (projD hG G.T') fun g => G.projD_tr hG g).comp_left
    (T₃ := G.transportD) (ContinuousLinearMap.id ℂ (LBond G.T → Mat)) (ContinuousLinearMap.id ℂ (LBond G.T' → Mat))
    fun g => rfl
  exact FamTransport.sum_congr (h1.sumElim (G.famTransport_zopU hG hSbs 𝔔 RW)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- **The local operator `F''_□` under the transports**, at a cube with `CubeOK` and `□̃⁹ ⊆ X`, `□̃^{K_Γ} ⊆ X`, at
quadruples related by the grid map on `□̃^{K_Γ}`, admissible there, at which both series converge. -/
theorem FAU_transport (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hSbs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs)
    (hK : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K')
    {KΓ : ℕ} {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hq : G.CubeOK Φ.U Φ'.U q) (hg : G.Good q)
    (hKX : enl q KΓ ⊆ G.X) (hKX' : enl (G.cm q) KΓ ⊆ G.τ.map '' G.X)
    (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 (enl q KΓ) Φ)
    (hE : Φ'.EqOn (G.τ.transportQuad (enl q KΓ) Φ) (G.τ.map '' enl q KΓ))
    (hs : Summable fun ι : {ι | (ω ι).X ⊆ enl q KΓ} => K ι.1 Φ)
    (hs' : Summable fun ι' : {ι' | (ω' ι').X ⊆ enl (G.cm q) KΓ} => K' ι'.1 Φ') (x : ℝ) (f : LBond G.T → Mat) :
    FAU hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x (G.cm q) Φ' (G.transportD f) =
      G.transportD (FAU hG G.hD K ω KΓ Sbs (SsqU G.hD) x q Φ f) := by
  obtain ⟨e, he⟩ := hK
  -- the indices with walks in `□̃^{K_Γ}` and in `(τ□)̃^{K_Γ}`
  have hdom : ∀ ι : {ι | (ω ι).X ⊆ enl q KΓ}, (ω ι.1).X ⊆ G.X := fun ι => ι.2.trans hKX
  have hdom' : ∀ ι' : {ι' | (ω' ι').X ⊆ enl (G.cm q) KΓ}, (ω' ι'.1).X ⊆ G.τ.map '' G.X := fun ι' => ι'.2.trans hKX'
  have hfw : ∀ ι : {ι | (ω ι).X ⊆ enl q KΓ}, (ω' (e ⟨ι.1, hdom ι⟩).1).X ⊆ enl (G.cm q) KΓ := fun ι => by
    rw [G.walkImage_sub_enl (he ⟨ι.1, hdom ι⟩).1 (hdom ι) hsm hg]
    exact ι.2
  have hbw : ∀ ι' : {ι' | (ω' ι').X ⊆ enl (G.cm q) KΓ}, (ω (e.symm ⟨ι'.1, hdom' ι'⟩).1).X ⊆ enl q KΓ := fun ι' => by
    have himg := (he (e.symm ⟨ι'.1, hdom' ι'⟩)).1
    rw [e.apply_symm_apply] at himg
    rw [← G.walkImage_sub_enl himg (e.symm ⟨ι'.1, hdom' ι'⟩).2 hsm hg]
    exact ι'.2
  let eI : {ι | (ω ι).X ⊆ enl q KΓ} ≃ {ι' | (ω' ι').X ⊆ enl (G.cm q) KΓ} :=
    { toFun := fun ι => ⟨(e ⟨ι.1, hdom ι⟩).1, hfw ι⟩
      invFun := fun ι' => ⟨(e.symm ⟨ι'.1, hdom' ι'⟩).1, hbw ι'⟩
      left_inv := fun ι => by
        apply Subtype.ext
        show (e.symm ⟨(e ⟨ι.1, hdom ι⟩).1, _⟩).1 = ι.1
        rw [Subtype.coe_eta, e.symm_apply_apply]
      right_inv := fun ι' => by
        apply Subtype.ext
        show (e ⟨(e.symm ⟨ι'.1, hdom' ι'⟩).1, _⟩).1 = ι'.1
        rw [Subtype.coe_eta, e.apply_symm_apply] }
  -- the terms of corresponding indices
  have hterm : ∀ (ι : {ι | (ω ι).X ⊆ enl q KΓ}) (g : LBond G.T → Mat),
      K' (eI ι).1 Φ' (G.transportD g) = G.transportD (K ι.1 Φ g) := fun ι g => by
    have hsub : (ω ι.1).X ⊆ enl q KΓ := ι.2
    refine (he ⟨ι.1, hdom ι⟩).2 Φ Φ' (admissible_mono hΦ hsub) ?_ g
    exact Quad.EqOn.trans' (hE.mono (Set.image_mono hsub)) (G.τ.transportQuad_eqOn hsub (hsub.trans hKX) Φ)
  -- the series
  have hsum : ∀ g : LBond G.T → Mat, (∑' ι' : {ι' | (ω' ι').X ⊆ enl (G.cm q) KΓ}, K' ι'.1 Φ') (G.transportDl g) =
      G.transportDl ((∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) g) := fun g => by
    rw [clm_tsum_apply hs', clm_tsum_apply hs, ← eI.tsum_eq]
    have hsg : Summable fun ι : {ι | (ω ι).X ⊆ enl q KΓ} => K ι.1 Φ g := clm_summable_apply hs g
    calc (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K' (eI ι).1 Φ' (G.transportDl g))
        = ∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, G.transportDc (K ι.1 Φ g) := tsum_congr fun ι => hterm ι g
      _ = G.transportDc (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ g) := (G.transportDc.map_tsum hsg).symm
  -- the restrictions
  have hRA : ∀ v : LBond G.T → Mat, restrBonds {c | c ∈ Sbs' ∧ c ∈ SsqU G.hD' (G.cm q)} (G.transportDl v) =
      G.transportDl (restrBonds {c | c ∈ Sbs ∧ c ∈ SsqU G.hD q} v) := fun v =>
    G.restrBonds_tr (fun c hc => and_congr (hSbs c hc) (G.biSsq_iff hq c hc)) v
  have hRB : ∀ v : LBond G.T → Mat, restrBonds {c | c ∈ SsqU G.hD' (G.cm q) ∧ c ∉ Sbs'} (G.transportDl v) =
      G.transportDl (restrBonds {c | c ∈ SsqU G.hD q ∧ c ∉ Sbs} v) := fun v =>
    G.restrBonds_tr (fun c hc => and_congr (G.biSsq_iff hq c hc) (not_congr (hSbs c hc))) v
  have hP : ∀ v : LBond G.T → Mat, projD hG G.T' (G.transportDl v) = G.transportDl (projD hG G.T v) := fun v =>
    G.projD_tr hG v
  show (FSqG hG {c | c ∈ Sbs' ∧ c ∈ SsqU G.hD' (G.cm q)}
        (∑' ι' : {ι' | (ω' ι').X ⊆ enl (G.cm q) KΓ}, K' ι'.1 Φ') x +
      (((x : ℝ) : ℂ) + 1) • restrBonds {c | c ∈ SsqU G.hD' (G.cm q) ∧ c ∉ Sbs'} :
        (LBond G.T' → Mat) →L[ℂ] (LBond G.T' → Mat)) (G.transportDl f) =
    G.transportDl ((FSqG hG {c | c ∈ Sbs ∧ c ∈ SsqU G.hD q} (∑' ι : {ι | (ω ι).X ⊆ enl q KΓ}, K ι.1 Φ) x +
      (((x : ℝ) : ℂ) + 1) • restrBonds {c | c ∈ SsqU G.hD q ∧ c ∉ Sbs} :
        (LBond G.T → Mat) →L[ℂ] (LBond G.T → Mat)) f)
  simp only [FSqG, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply]
  simp only [map_add, map_smul, map_sub, ← hRA, ← hRB, ← hP, ← hsum]

/-- **The local inverse `Γ''_□ = gamU 𝔔 R_W S'_□ F''_□` under the transports**, at a cube with `CubeOK` and
`□̃^{R_W+9} ⊆ X`, at quadruples related by the grid map on `□̃^{R_W+9}`, admissible there, whose image is admissible
for the domains `𝔔₂` of the second setting, at which both series converge, for `K_Γ ≤ R_W + 9`. -/
theorem gamU_transport (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {𝔔₂ : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)}
    {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hSbs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs)
    (hK : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K')
    {KΓ : ℕ} (hKW : KΓ ≤ RW + 9) {Φ : Quad G.T N} {Φ' : Quad G.T' N} (hq : G.CubeOK Φ.U Φ'.U q) (hg : G.Good q)
    (hRX : enl q (RW + 9) ⊆ G.X) (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 (enl q (RW + 9)) Φ)
    (hE : Φ'.EqOn (G.τ.transportQuad (enl q (RW + 9)) Φ) (G.τ.map '' enl q (RW + 9)))
    (hΦ' : WalkFamilies.Admissible G.hD' RW 𝔔₂ (enl (G.cm q) (RW + 9)) Φ')
    (hs : Summable fun ι : {ι | (ω ι).X ⊆ enl q KΓ} => K ι.1 Φ)
    (hs' : Summable fun ι' : {ι' | (ω' ι').X ⊆ enl (G.cm q) KΓ} => K' ι'.1 Φ') (x : ℝ) (f : LBond G.T → Mat) :
    gamU (hD := G.hD') (RW := RW) 𝔔₂ RW (SsqU G.hD') (FAU hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x) (G.cm q) Φ'
        (G.transportD f) =
      G.transportD (gamU (hD := G.hD) (RW := RW) 𝔔 RW (SsqU G.hD) (FAU hG G.hD K ω KΓ Sbs (SsqU G.hD) x) q Φ f) := by
  have hKR : enl q KΓ ⊆ enl q (RW + 9) := enl_mono _ hKW
  have hKX' : enl (G.cm q) KΓ ⊆ G.τ.map '' G.X :=
    (enl_mono _ hKW).trans (G.enl_img_big hg hsm hRX)
  have hEK : Φ'.EqOn (G.τ.transportQuad (enl q KΓ) Φ) (G.τ.map '' enl q KΓ) :=
    Quad.EqOn.trans' (hE.mono (Set.image_mono hKR)) (G.τ.transportQuad_eqOn hKR (hKR.trans hRX) Φ)
  have hF := fun v => G.FAU_transport hG hsm hSbs hK hq hg (hKR.trans hRX) hKX' (admissible_mono hΦ hKR) hEK hs hs' x v
  have hRi : ∀ (A : Set (LBond G.T)) u, restrBonds (N := N) A (restrBonds A u) = restrBonds A u := fun A u =>
    congrArg (fun T => T u) (restr_idem (N := N) A)
  have hRi' : ∀ (A : Set (LBond G.T')) u, restrBonds (N := N) A (restrBonds A u) = restrBonds A u := fun A u =>
    congrArg (fun T => T u) (restr_idem (N := N) A)
  have hFl := FAU_restr hG G.hD K ω KΓ Sbs (SsqU G.hD) x q Φ
  have hFl' := FAU_restr hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x (G.cm q) Φ'
  have e1 : gamU (hD := G.hD') (RW := RW) 𝔔₂ RW (SsqU G.hD') (FAU hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x) (G.cm q) Φ' =
      gamOf (biSsq G.hD' (G.cm q)) (FAU hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x (G.cm q) Φ') := if_pos hΦ'
  have e0 : gamU (hD := G.hD) (RW := RW) 𝔔 RW (SsqU G.hD) (FAU hG G.hD K ω KΓ Sbs (SsqU G.hD) x) q Φ =
      gamOf (biSsq G.hD q) (FAU hG G.hD K ω KΓ Sbs (SsqU G.hD) x q Φ) := if_pos hΦ
  rw [e1, e0]
  refine gamOf_transport G.transportDl _ _ _ _ (fun v => (G.restrBiS_transport hq v).symm) (fun v => ?_) (fun w => ?_)
    hF (fun w hw => G.biS_surj hq w hw) (fun u hu h0 => G.biS_inj hq u hu h0) f
  · have h1 := congrArg (fun T => T (restrBonds (SsqU G.hD q) v)) hFl.1
    have h2 := congrArg (fun T => T v) hFl.2
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    show restrBonds (SsqU G.hD q) (FAU hG G.hD K ω KΓ Sbs (SsqU G.hD) x q Φ (restrBonds (SsqU G.hD q) v)) =
      FAU hG G.hD K ω KΓ Sbs (SsqU G.hD) x q Φ v
    rw [h1, h2]
  · have h1 := congrArg (fun T => T (restrBonds (SsqU G.hD' (G.cm q)) w)) hFl'.1
    have h2 := congrArg (fun T => T w) hFl'.2
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    show restrBonds (SsqU G.hD' (G.cm q)) (FAU hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x (G.cm q) Φ'
        (restrBonds (SsqU G.hD' (G.cm q)) w)) = FAU hG G.hD' K' ω' KΓ Sbs' (SsqU G.hD') x (G.cm q) Φ' w
    rw [h1, h2]

end WGrid

end GridMaps
end CoreLean

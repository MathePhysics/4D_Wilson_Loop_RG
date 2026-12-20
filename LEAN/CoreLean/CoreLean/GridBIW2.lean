import CoreLean.GridBIW1

/-! # The local operators `F_□` and the local inverses `Γ_□` of `lem:block-inverse-walks` under grid maps

A walk and its image have corresponding regions (`walkImage_X`), so a walk lies in `□̃^a` if and only if its image lies
in `(τ□)̃^a` (`walkImage_sub_enl`). The family `𝒜 = (𝒴_ι) ∪ (𝒵_□)` of the shifted operator being transported, its
indices with walks in `□̃^{32L}` correspond to those with walks in `(τ□)̃^{32L}`, and at quadruples related by the grid
map on `□̃^{32L}` at which the two series `Σ_{I_□}𝒜_ι` converge, `F_□ = 1_{S_□}(Σ_{I_□}𝒜_ι)1_{S_□}` is transported
(`Fsh_transport`); then so is its inverse on `S_□`, `Γ_□` (`Γsh_transport`, from `gamOf_transport`).
* `WGrid.walkImage_X`, `WGrid.walkImage_sub_enl`, `admissible_mono`, `WGrid.transportDc`, `WGrid.Fsh_transport`,
  `WGrid.Γsh_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Admissibility on a region gives admissibility on its subsets. -/
lemma admissible_mono {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {Y Y' : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N} (h : WalkFamilies.Admissible hD RW 𝔔 Y Φ) (hY : Y' ⊆ Y) :
    WalkFamilies.Admissible hD RW 𝔔 Y' Φ :=
  fun q r h1 h2 h3 => h q r h1 h2 (h3.trans hY)

namespace WGrid

variable (G : WGrid)

/-- **The regions of a walk and of its image correspond**, for walks in `X` with radii `r ≤ R_W`,
`2(R_W + 10)P ≤ N₀`. -/
lemma walkImage_X {RW : ℕ} {ω : RWalk G.hD RW} {ω' : RWalk G.hD' RW} (h : WalkImage G.τ G.hk ω ω')
    (hX : ω.X ⊆ G.X) (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T) :
    ω'.X = G.τ.map '' ω.X := by
  have hgood : ∀ c ∈ ω.cubes, G.Good c.1 ∧ enl c.1 (c.2 + 9) ⊆ G.X := fun c hc => by
    have hsub : enl c.1 (c.2 + 9) ⊆ ω.X := fun x hx => Set.mem_iUnion₂.2 ⟨c, hc, hx⟩
    exact ⟨⟨(ω.mem c hc).1, fun x hx => hX (hsub (enl_mono c.1 (by omega) hx))⟩, hsub.trans hX⟩
  ext y
  constructor
  · intro hy
    obtain ⟨c', hc', hy'⟩ := Set.mem_iUnion₂.1 hy
    rw [h] at hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    obtain ⟨hg, hsub⟩ := hgood c hc
    have hlev := G.good_level hg
    have hr := (ω.mem c hc).2
    have hsm' : 2 * (c.2 + 9 + 1) * G.T.L ^ (G.T.mM + (c.1.1 : ℕ)) ≤ SequenceAverages.N0 G.T := by
      show 2 * (c.2 + 9 + 1) * G.S.L ^ (G.mw + (c.1.1 : ℕ)) ≤ SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC)
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_right G.S.Lpos (by omega))).trans hsm
    obtain ⟨x, hx, rfl⟩ := G.τ.enl_image' G.hk G.hL rfl c.1 (by omega) (c.2 + 9) hsub hsm' hy'
    exact ⟨x, Set.mem_iUnion₂.2 ⟨c, hc, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hx'⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨hg, hsub⟩ := hgood c hc
    have hlev := G.good_level hg
    have href := hg.2 (refSite_mem_enl c.1 9)
    have hci := hg.2 (ciSite_mem_enl c.1 9)
    refine Set.mem_iUnion₂.2 ⟨(G.cm c.1, c.2), ?_, ?_⟩
    · rw [h]
      exact List.mem_map.2 ⟨c, hc, rfl⟩
    · exact (G.τ.mem_enl_map G.hk G.hL rfl c.1 (by omega) href hci (c.2 + 9) (hsub hx')).1 hx'

/-- **A walk lies in `□̃^a` if and only if its image lies in `(τ□)̃^a`**, for a good cube. -/
lemma walkImage_sub_enl {RW : ℕ} {ω : RWalk G.hD RW} {ω' : RWalk G.hD' RW} (h : WalkImage G.τ G.hk ω ω')
    (hX : ω.X ⊆ G.X) (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    {q : Cube G.T G.hM G.hR} (hq : G.Good q) (a : ℕ) : ω'.X ⊆ enl (G.cm q) a ↔ ω.X ⊆ enl q a := by
  have hlev := G.good_level hq
  have href := hq.2 (refSite_mem_enl q 9)
  have hci := hq.2 (ciSite_mem_enl q 9)
  rw [G.walkImage_X h hX hsm]
  constructor
  · intro h' x hx
    exact (G.τ.mem_enl_map G.hk G.hL rfl q (by omega) href hci a (hX hx)).2 (h' ⟨x, hx, rfl⟩)
  · rintro h' _ ⟨x, hx, rfl⟩
    exact (G.τ.mem_enl_map G.hk G.hL rfl q (by omega) href hci a (hX hx)).1 (h' hx)

/-- The transport of the data as a continuous linear map. -/
def transportDc : (LBond G.T → Mat) →L[ℂ] (LBond G.T' → Mat) := LinearMap.toContinuousLinearMap G.transportDl

lemma transportDc_apply (ν : LBond G.T → Mat) : G.transportDc ν = G.transportD ν := rfl

variable {GG : GaugeGroup N} (hG : GG.LieInput) {RW : ℕ} (m : ℝ) {I I' : Type}
  {ωY : I → RWalk G.hD RW} {ωY' : I' → RWalk G.hD' RW}
  {KY : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
  {KY' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
  {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}

/-- **`F_□ = 1_{S_□}(Σ_{I_□}𝒜_ι)1_{S_□}` under the transports**, at quadruples related by the grid map on `□̃^{32L}`,
admissible there, at which both series converge. -/
theorem Fsh_transport (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hA : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Awalk G.hD RW ωY) (Aterm G.hD hG m KY) (Awalk G.hD' RW ωY') (Aterm G.hD' hG m KY'))
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK Φ.U Φ'.U q) (hg : G.Good q)
    (h32 : enl q (32 * G.T.L) ⊆ G.X) (h32' : enl (G.cm q) (32 * G.T.L) ⊆ G.τ.map '' G.X)
    (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ)
    (hE : Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)))
    (hs : Summable fun ι : Isq G.hD RW ωY q => Aterm G.hD hG m KY ι.1 Φ)
    (hs' : Summable fun ι' : Isq G.hD' RW ωY' (G.cm q) => Aterm G.hD' hG m KY' ι'.1 Φ') (f : LBond G.T → Mat) :
    Fsh G.hD' RW hG m KY' ωY' (G.cm q) Φ' (G.transportD f) = G.transportD (Fsh G.hD RW hG m KY ωY q Φ f) := by
  obtain ⟨e, he⟩ := hA
  have hL : 32 * G.T'.L = 32 * G.T.L := by show 32 * G.S'.L = 32 * G.S.L; rw [G.hL]
  -- the indices with walks in `□̃^{32L}` and in `(τ□)̃^{32L}`
  have hdom : ∀ ι : Isq G.hD RW ωY q, (Awalk G.hD RW ωY ι.1).X ⊆ G.X := fun ι => ι.2.trans h32
  have hdom' : ∀ ι' : Isq G.hD' RW ωY' (G.cm q), (Awalk G.hD' RW ωY' ι'.1).X ⊆ G.τ.map '' G.X := fun ι' =>
    (show (Awalk G.hD' RW ωY' ι'.1).X ⊆ enl (G.cm q) (32 * G.T'.L) from ι'.2).trans (by rw [hL]; exact h32')
  have hfw : ∀ ι : Isq G.hD RW ωY q, (Awalk G.hD' RW ωY' (e ⟨ι.1, hdom ι⟩).1).X ⊆ enl (G.cm q) (32 * G.T'.L) :=
    fun ι => by
      rw [hL, G.walkImage_sub_enl (he ⟨ι.1, hdom ι⟩).1 (hdom ι) hsm hg]
      exact ι.2
  have hbw : ∀ ι' : Isq G.hD' RW ωY' (G.cm q),
      (Awalk G.hD RW ωY (e.symm ⟨ι'.1, hdom' ι'⟩).1).X ⊆ enl q (32 * G.T.L) := fun ι' => by
    have himg := (he (e.symm ⟨ι'.1, hdom' ι'⟩)).1
    rw [e.apply_symm_apply] at himg
    rw [← G.walkImage_sub_enl himg (e.symm ⟨ι'.1, hdom' ι'⟩).2 hsm hg, ← hL]
    exact ι'.2
  let eI : Isq G.hD RW ωY q ≃ Isq G.hD' RW ωY' (G.cm q) :=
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
  have hterm : ∀ (ι : Isq G.hD RW ωY q) (g : LBond G.T → Mat),
      Aterm G.hD' hG m KY' (eI ι).1 Φ' (G.transportD g) = G.transportD (Aterm G.hD hG m KY ι.1 Φ g) := fun ι g => by
    have hsub : (Awalk G.hD RW ωY ι.1).X ⊆ enl q (32 * G.T.L) := ι.2
    refine (he ⟨ι.1, hdom ι⟩).2 Φ Φ' (admissible_mono hΦ hsub) ?_ g
    exact Quad.EqOn.trans' (hE.mono (Set.image_mono hsub)) (G.τ.transportQuad_eqOn hsub (hsub.trans h32) Φ)
  -- the series
  set g := restrBonds (biSsq G.hD q) f with hgdef
  have hq1 := hq.1
  have hsq : sBonds (sq0 (ΩD := Set.univ) q) = biSsq G.hD q := by unfold biSsq; rw [if_pos hq1]
  have hsq' : sBonds (sq0 (ΩD := Set.univ) (G.cm q)) = biSsq G.hD' (G.cm q) := by
    unfold biSsq; rw [if_pos hq.2.1]
  show restrBonds (sBonds (sq0 (ΩD := Set.univ) (G.cm q)))
      ((∑' ι' : Isq G.hD' RW ωY' (G.cm q), Aterm G.hD' hG m KY' ι'.1 Φ')
        (restrBonds (sBonds (sq0 (ΩD := Set.univ) (G.cm q))) (G.transportD f))) =
    G.transportD (restrBonds (sBonds (sq0 (ΩD := Set.univ) q))
      ((∑' ι : Isq G.hD RW ωY q, Aterm G.hD hG m KY ι.1 Φ) (restrBonds (sBonds (sq0 (ΩD := Set.univ) q)) f)))
  rw [hsq, hsq', G.restrBiS_transport hq, ← hgdef, clm_tsum_apply hs',
    clm_tsum_apply hs, ← eI.tsum_eq]
  have hsg : Summable fun ι : Isq G.hD RW ωY q => Aterm G.hD hG m KY ι.1 Φ g :=
    clm_summable_apply hs g
  have e1 : (∑' ι : Isq G.hD RW ωY q, Aterm G.hD' hG m KY' (eI ι).1 Φ' (G.transportD g)) =
      G.transportD (∑' ι : Isq G.hD RW ωY q, Aterm G.hD hG m KY ι.1 Φ g) := by
    calc (∑' ι : Isq G.hD RW ωY q, Aterm G.hD' hG m KY' (eI ι).1 Φ' (G.transportD g))
        = ∑' ι : Isq G.hD RW ωY q, G.transportDc (Aterm G.hD hG m KY ι.1 Φ g) := tsum_congr fun ι => hterm ι g
      _ = G.transportDc (∑' ι : Isq G.hD RW ωY q, Aterm G.hD hG m KY ι.1 Φ g) := (G.transportDc.map_tsum hsg).symm
  rw [e1, G.restrBiS_transport hq]

/-- **The local inverse `Γ_□ = gamOf S_□ F_□` under the transports.** -/
theorem Γsh_transport (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hA : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Awalk G.hD RW ωY) (Aterm G.hD hG m KY) (Awalk G.hD' RW ωY') (Aterm G.hD' hG m KY'))
    {Φ : Quad G.T N} {Φ' : Quad G.T' N} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK Φ.U Φ'.U q) (hg : G.Good q)
    (h32 : enl q (32 * G.T.L) ⊆ G.X) (h32' : enl (G.cm q) (32 * G.T.L) ⊆ G.τ.map '' G.X)
    (hΦ : WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ)
    (hE : Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)))
    (hs : Summable fun ι : Isq G.hD RW ωY q => Aterm G.hD hG m KY ι.1 Φ)
    (hs' : Summable fun ι' : Isq G.hD' RW ωY' (G.cm q) => Aterm G.hD' hG m KY' ι'.1 Φ') (f : LBond G.T → Mat) :
    Γsh G.hD' RW hG m KY' ωY' (G.cm q) Φ' (G.transportD f) = G.transportD (Γsh G.hD RW hG m KY ωY q Φ f) := by
  have hsq : sBonds (sq0 (ΩD := Set.univ) q) = biSsq G.hD q := by unfold biSsq; rw [if_pos hq.1]
  have hsq' : sBonds (sq0 (ΩD := Set.univ) (G.cm q)) = biSsq G.hD' (G.cm q) := by
    unfold biSsq; rw [if_pos hq.2.1]
  have hRi : ∀ (A : Set (LBond G.T)) u, restrBonds (N := N) A (restrBonds A u) = restrBonds A u := fun A u =>
    congrArg (fun T => T u) (restr_idem (N := N) A)
  have hRi' : ∀ (A : Set (LBond G.T')) u, restrBonds (N := N) A (restrBonds A u) = restrBonds A u := fun A u =>
    congrArg (fun T => T u) (restr_idem (N := N) A)
  show gamOf (sBonds (sq0 (ΩD := Set.univ) (G.cm q))) (Fsh G.hD' RW hG m KY' ωY' (G.cm q) Φ') (G.transportDl f) =
    G.transportDl (gamOf (sBonds (sq0 (ΩD := Set.univ) q)) (Fsh G.hD RW hG m KY ωY q Φ) f)
  rw [hsq, hsq']
  refine gamOf_transport G.transportDl _ _ _ _ (fun v => (G.restrBiS_transport hq v).symm) (fun v => ?_) (fun w => ?_)
    (fun v => G.Fsh_transport hG m hsm hA hq hg h32 h32' hΦ hE hs hs' v) (fun w hw => G.biS_surj hq w hw)
    (fun u hu h0 => G.biS_inj hq u hu h0) f
  · show restrBonds (biSsq G.hD q) (restrBonds (sBonds (sq0 (ΩD := Set.univ) q))
        ((∑' ι : Isq G.hD RW ωY q, Aterm G.hD hG m KY ι.1 Φ)
          (restrBonds (sBonds (sq0 (ΩD := Set.univ) q)) (restrBonds (biSsq G.hD q) v)))) =
      restrBonds (sBonds (sq0 (ΩD := Set.univ) q))
        ((∑' ι : Isq G.hD RW ωY q, Aterm G.hD hG m KY ι.1 Φ) (restrBonds (sBonds (sq0 (ΩD := Set.univ) q)) v))
    rw [hsq, hRi, hRi]
  · show restrBonds (biSsq G.hD' (G.cm q)) (restrBonds (sBonds (sq0 (ΩD := Set.univ) (G.cm q)))
        ((∑' ι' : Isq G.hD' RW ωY' (G.cm q), Aterm G.hD' hG m KY' ι'.1 Φ')
          (restrBonds (sBonds (sq0 (ΩD := Set.univ) (G.cm q))) (restrBonds (biSsq G.hD' (G.cm q)) w)))) =
      restrBonds (sBonds (sq0 (ΩD := Set.univ) (G.cm q)))
        ((∑' ι' : Isq G.hD' RW ωY' (G.cm q), Aterm G.hD' hG m KY' ι'.1 Φ')
          (restrBonds (sBonds (sq0 (ΩD := Set.univ) (G.cm q))) w))
    rw [hsq', hRi', hRi']

end WGrid

end GridMaps
end CoreLean

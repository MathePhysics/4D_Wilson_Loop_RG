module

public import CoreLean.LABadFn

@[expose] public section

/-! # The functions `ζ_i` of the constituents under a grid map

BALABAN_CORE.tex, `def:constituents` and the proof of `prop:localised-action`(ii): the functions
`ζ_∅ = ∏_{m ⩽ n} b_{m+1}` and `ζ_{(m,□)} = ζ^{(m)}_□ ∏_{m < m' ⩽ n} b_{m'+1}` (`seqZeta`) are formed from the cubes of
the steps and the bad functions, which the grid map carries (`badFn_map`). With the hypotheses at the scale `n` (the
divisibility of the translation, the sizes of the tori, the deep neighbourhood of radius `11L^{m_M+n}` of the site) and
the numbers of the cubes of each scale (`ellT = Ms_m`, `M` even), the bad functions of every scale `m ⩽ n` are carried
(`badFn_map_le`), and so are `ζ_∅` (`seqZeta_none_map`) and `ζ_{(m,□)}` at the image cube (`seqZeta_some_map`).
* `badFn_map_le`, `seqZeta_none_map`, `seqZeta_some_map`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

namespace WGrid

variable {G : WGrid}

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
  {x : Site (SequenceAverages.N0 G.T)}
  (hdeep : ∀ w : Fin 4 → ℤ, (∀ ν, |w ν| ≤ 11 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ)) → ofs x w ∈ G.X)

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hdeep in
/-- **The bad functions of every scale `m ⩽ n` are carried.** -/
lemma badFn_map_le {m : ℕ} (hmn : m ≤ G.n) : badFn G.S' m (G.T'.ef (G.τ.map x)) = badFn G.S m (G.T.ef x) := by
  have hLpos := G.S.Lpos
  have hpow : G.S.L ^ (G.S.mM + m) ∣ G.S.L ^ (G.S.mM + G.n) := pow_dvd_pow _ (by omega)
  have hpowle : G.S.L ^ (G.S.mM + m) ≤ G.S.L ^ (G.S.mM + G.n) := Nat.pow_le_pow_right hLpos (by omega)
  have hpowle' : ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by exact_mod_cast hpowle
  obtain ⟨M, hM, hMe, hp⟩ := hMs m hmn
  obtain ⟨M', hM', hMe', hp'⟩ := hMs' m hmn
  refine badFn_map hmM hmn (fun h μ => (Int.natCast_dvd_natCast.2 hpow).trans (hvd h μ)) (hpow.trans hdN)
    (hpow.trans hdN') (by omega) (by omega) hM hMe hp hM' hMe' hp'
    (by linarith only [hsm, hpowle']) (by linarith only [hsm', hpowle']) (h3s m hmn).1 (h3s m hmn).2
    fun w hw => hdeep w fun ν => (hw ν).trans (by linarith only [hpowle'])

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hdeep in
/-- **`ζ_∅` is carried.** -/
lemma seqZeta_none_map :
    seqZeta G.S' G.n none (G.T'.ef (G.τ.map x)) = seqZeta G.S G.n none (G.T.ef x) := by
  show ∏ m ∈ Finset.range (G.n + 1), badFn G.S' m (G.T'.ef (G.τ.map x)) =
    ∏ m ∈ Finset.range (G.n + 1), badFn G.S m (G.T.ef x)
  exact Finset.prod_congr rfl fun m hm =>
    badFn_map_le hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hdeep (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))

include hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hdeep in
/-- **`ζ_{(m,□)}` is carried** to the image cube `□'` (`s k' = cellMap(sk)`). -/
lemma seqZeta_some_map (m : Fin (G.n + 1)) (k : Fin 4 → Fin (stepQ G.S m)) (hk : IsGood G.S m k)
    (k' : Fin 4 → Fin (stepQ G.S' m)) (hk' : IsGood G.S' m k')
    (hkk : kPt G.S' m k' = G.cellMap (kPt G.S m k)) (hkX : crd G.T 0 (kPt G.S m k) ∈ G.X) :
    seqZeta G.S' G.n (some ⟨m, ⟨k', hk'⟩⟩) (G.T'.ef (G.τ.map x)) =
      seqZeta G.S G.n (some ⟨m, ⟨k, hk⟩⟩) (G.T.ef x) := by
  have hx : x ∈ G.X := by
    have := hdeep 0 (fun ν => by rw [Pi.zero_apply, abs_zero]; positivity)
    rwa [GridMaps.ofs_zero] at this
  have hmn : (m : ℕ) ≤ G.n := Nat.lt_succ_iff.1 m.2
  have hz : scaleZeta G.S' m k' (G.T'.ef (G.τ.map x)) = scaleZeta G.S m k (G.T.ef x) := by
    have := stepZeta_map hmM k k' (c₀ := kPt G.S m k) (kPt_lat_pi k) (fun ν => rfl)
      (fun ν => by rw [← hkk]; rfl) hkX (h3s m hmn).1 (h3s m hmn).2 hx
    exact this
  show scaleZeta G.S' m k' (G.T'.ef (G.τ.map x)) * ∏ m' ∈ Finset.Ioc (m : ℕ) G.n, badFn G.S' m' (G.T'.ef (G.τ.map x)) =
    scaleZeta G.S m k (G.T.ef x) * ∏ m' ∈ Finset.Ioc (m : ℕ) G.n, badFn G.S m' (G.T.ef x)
  rw [hz]
  congr 1
  exact Finset.prod_congr rfl fun m' hm' =>
    badFn_map_le hmM hvd hdN hdN' hab hab' hMs hMs' hsm hsm' h3s hdeep (Finset.mem_Ioc.1 hm').2

end WGrid
end GridMaps
end CoreLean

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee, Benjamin Fehrman, Tuomo Kuusi, Amélie Loher
-/
module

public import IsotropicDrift.Construction.KitSpec
import IsotropicDrift.Proofs.KitMonotone.Merged
import IsotropicDrift.Proofs.CloseExtension.Extension
import IsotropicDrift.Proofs.Fill.FillBorel
import IsotropicDrift.Proofs.Sweep.PSweep

/-!
# `kit_exists`, assembled

Each component of `KitSpec` is proved with its own constants (`p_clearing_lift`,
`p_extension`, `p_fill`, `p_sweep`, `l_flattening_current`). Every specification is monotone in the
numerical order on the constants (`KitMonotone.Specs`), so the constants of the four proofs have
a common numerical upper bound, which keeps the fixed bumps of the first. The kit takes its bumps
from that upper bound.
-/

public section

namespace IsotropicDrift.Construction

variable {d : ℕ}

/-- **Non-vacuity of the kit**: there are constants and a kit satisfying `KitSpec`
at every parameter set in dimension at least three (Section 8; ARCH §0.4). -/
theorem kit_exists (hd : 3 ≤ d) : ∃ κ : KitConstants d, ∃ kit : Kit d, ∀ p, KitSpec κ p kit := by
  obtain ⟨κa, ⟨lift, hlift⟩, -, qhat, hflat⟩ := exists_constants_clearing_flattening hd
  obtain ⟨κb, ext, hext⟩ := p_extension hd
  obtain ⟨κc, Φf, Lf, Lsf, ΦD, hfill⟩ := p_fill hd
  obtain ⟨κe, SQ, SΘ, hsweep⟩ := p_sweep hd
  obtain ⟨κ, hκa, hκ⟩ := KitConstants.exists_numUpper κa ![κa, κb, κc, κe]
  have ha : κa.NumLE κ := KitConstants.numLE_of_le hκa
  have hb : κb.NumLE κ := hκ 1
  have hc : κc.NumLE κ := hκ 2
  have he : κe.NumLE κ := hκ 3
  refine ⟨κ, ⟨lift, ext, Φf, Lf, Lsf, ΦD, SQ, SΘ, qhat, κ.mollifier, κ.partition⟩, fun p => ?_⟩
  exact ⟨(hlift p).mono_num ha, (hext p).mono_num hb, ((hfill p).1).mono_num hc,
    ((hfill p).2.1).mono_num hc, (hfill p).2.2, (hsweep p).mono_num he, hflat.mono_num ha,
    rfl, rfl⟩

end IsotropicDrift.Construction

end

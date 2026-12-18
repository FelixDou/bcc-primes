import NoShiuPlan

/-!
# NSTarget1201: the counted target `NoShiu.Main` from the root and the four pieces

For `pg lean n42 --uses n55 --uses n72 --uses n74 --uses n75 --uses n50`.
The same term as `NSRoot1191.target_of`, in its own file, so that the target's pass does not
carry the root node's proof file. Fresh namespace.
-/

namespace NSTarget1201

theorem target_of (hRoot : NoShiuPlan.Root) (hR : CofPlan.Reduce) (hS : CofPlan.Split)
    (hI : CofPlan.TypeITerm) (hII : NoShiuPlan.TypeIITermNS) : NoShiu.Main :=
  hRoot hR hS hI hII

end NSTarget1201

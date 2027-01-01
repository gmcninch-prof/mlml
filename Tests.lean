-- Root of the unit tests; run with `lake test`.
--
-- The tests are `#guard` commands, so they are checked at compile time:
-- a failing test is a build error at the offending line.

import Tests.Tokens
import Tests.Parse
import Tests.Pipeline
import Tests.Codec

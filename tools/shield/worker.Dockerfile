# Build offline from a reviewed digest and an audited, credential-free context.
ARG RUNNER
FROM ${RUNNER}
COPY --chown=0:0 oma/ /opt/oma/
COPY --chown=0:0 worker.py worker-export.lean worker-replay.lean /opt/
USER 65534:65534
WORKDIR /tmp
# Catch incomplete compiler/runtime archives before they can misclassify jobs.
RUN ["/opt/lean/bin/lean", "/opt/oma/tools/oma_guard.lean"]
ENTRYPOINT ["/usr/bin/python3", "-I", "/opt/worker.py", "run"]
